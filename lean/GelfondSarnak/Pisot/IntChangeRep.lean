import GelfondSarnak.Pisot.IntChangeShape

/-!
# The summand at a changed input as a chain coefficient (Appendix E, `d:pisot-integer-change`)

* `lastT`, `sPos`, `tPos`: the cut points of the chain of one input: after the reset `z` at `R₀`,
  each band with a shape `(e, f)` contributes its middle `[a_j + e, a_j + f)`; a band without shape
  contributes an empty middle at the end of the previous one; the last piece ends at `Top`.
* `upperWord_rev_split`: the low-first upper word is `p ++ z ++ w` at a reset.
* `table_pair_rep`: (d:pisot-centered) summand at a pair of inputs with resets as the coefficient
  `∑_x Φ(x) (Π(g(V₀, w₁), g(V₀, w₂)) Ψ₀)(x)` (`centered_pair_eq_coeff`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-! ### Cut points of a chain -/

/-- The end of the previous middle (or the base `R₀`) before the band `j`. -/
def lastT (R₀ : ℕ) (a : ℕ → ℕ) (sp : ℕ → Option (ℕ × ℕ)) : ℕ → ℕ
  | 0 => R₀
  | j + 1 => match sp j with
    | some ef => a j + ef.2
    | none => lastT R₀ a sp j

/-- The start of the middle `j` (`Top` from `m` on). -/
def sPos (R₀ Top m : ℕ) (a : ℕ → ℕ) (sp : ℕ → Option (ℕ × ℕ)) (j : ℕ) : ℕ :=
  if j < m then
    (match sp j with
    | some ef => a j + ef.1
    | none => lastT R₀ a sp j)
  else Top

/-- The end of the middle `j` (`Top` from `m` on). -/
def tPos (R₀ Top m : ℕ) (a : ℕ → ℕ) (sp : ℕ → Option (ℕ × ℕ)) (j : ℕ) : ℕ :=
  if j < m then
    (match sp j with
    | some ef => a j + ef.2
    | none => lastT R₀ a sp j)
  else Top

section Pos

variable {R₀ Top m C₀ : ℕ} {a : ℕ → ℕ} {sp : ℕ → Option (ℕ × ℕ)}

theorem tPos_eq_lastT {j : ℕ} (hj : j < m) : tPos R₀ Top m a sp j = lastT R₀ a sp (j + 1) := by
  rw [tPos, if_pos hj]
  rfl

theorem lastT_le (hR : R₀ ≤ a 0) (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1))
    (hsp : ∀ j ef, sp j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀) : ∀ j, lastT R₀ a sp j ≤ a j
  | 0 => hR
  | j + 1 => by
    have := hmono j
    have ih := lastT_le hR hmono hsp j
    unfold lastT
    rcases h : sp j with _ | ef
    · simp only; omega
    · simp only; have := hsp j ef h; omega

theorem lastT_le_sPos {j : ℕ} (hj : j < m) (hR : R₀ ≤ a 0) (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1))
    (hsp : ∀ j ef, sp j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀) :
    lastT R₀ a sp j ≤ sPos R₀ Top m a sp j := by
  have := lastT_le hR hmono hsp j
  unfold sPos
  rw [if_pos hj]
  rcases sp j with _ | ef
  · exact le_rfl
  · simp only; omega

theorem pos_mono (hR : R₀ ≤ a 0) (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1))
    (hsp : ∀ j ef, sp j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀) (hRT : R₀ ≤ Top)
    (hTop : ∀ j < m, a j + 2 * C₀ ≤ Top) :
    R₀ ≤ sPos R₀ Top m a sp 0 ∧ (∀ j, sPos R₀ Top m a sp j ≤ tPos R₀ Top m a sp j) ∧
      ∀ j, tPos R₀ Top m a sp j ≤ sPos R₀ Top m a sp (j + 1) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · by_cases h0 : 0 < m
    · exact lastT_le_sPos h0 hR hmono hsp
    · unfold sPos; rw [if_neg h0]; exact hRT
  · unfold sPos tPos
    split_ifs with hj
    · rcases h : sp j with _ | ef
      · exact le_rfl
      · simp only; have := hsp j ef h; omega
    · exact le_rfl
  · by_cases hj1 : j + 1 < m
    · rw [tPos_eq_lastT (by omega)]
      exact lastT_le_sPos hj1 hR hmono hsp
    · unfold sPos
      rw [if_neg hj1]
      unfold tPos
      split_ifs with hj
      · have hT := hTop j hj
        have hl := lastT_le hR hmono hsp j
        rcases h : sp j with _ | ef
        · simp only; omega
        · simp only; have := hsp j ef h; omega
      · exact le_rfl

theorem pieceStart_eq (j : ℕ) (hj : j ≤ m) :
    (if j = 0 then R₀ else tPos R₀ Top m a sp (j - 1)) = lastT R₀ a sp j := by
  rcases j with _ | j
  · rfl
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    exact tPos_eq_lastT (by omega)

end Pos

/-! ### The upper word at a reset -/

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- At a reset `z` at the place `R ≥ L`, the low-first upper word is `p ++ z ++ w`. -/
theorem upperWord_rev_split (Fr : PisotFrame (lowFirst M) β) {u L R : ℕ} (hz : zAt Fr u R)
    (hLR : L ≤ R) (hRT : R + Fr.z.length ≤ termHeight β S u L + 1) :
    (upperWord β S u L).reverse = toLetters β (digitsLF β (u : ℝ) L (R - L)) ++ Fr.z ++
      toLetters β (digitsLF β (u : ℝ) (R + Fr.z.length)
        (termHeight β S u L + 1 - (R + Fr.z.length))) := by
  rw [upperWord_reverse]
  unfold zAt at hz
  have hd : digitsLF β (u : ℝ) L (termHeight β S u L + 1 - L) =
      digitsLF β (u : ℝ) L (R - L) ++ digitsLF β (u : ℝ) R Fr.z.length ++
        digitsLF β (u : ℝ) (R + Fr.z.length) (termHeight β S u L + 1 - (R + Fr.z.length)) := by
    rw [show termHeight β S u L + 1 - L =
        (R - L) + (Fr.z.length + (termHeight β S u L + 1 - (R + Fr.z.length))) by omega,
      digitsLF_add, digitsLF_add, show L + (R - L) = R by omega, List.append_assoc]
  rw [hd, toLetters_append, toLetters_append, hz]

/-- Paper, Appendix E, (d:pisot-centered): at a pair of inputs with resets, the summand is the
matrix coefficient `∑_x Φ(x) (Π(g(V₀, w₁), g(V₀, w₂)) Ψ₀)(x)`. -/
theorem table_pair_rep (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) {H₁ H₂ : ℕ}
    (tab₁ : TermTable β S H₁) (tab₂ : TermTable β S H₂) (I₁ : Fin H₁ → ℕ) (I₂ : Fin H₂ → ℕ)
    (L : ℕ) {u₁ u₂ R₁ R₂ : ℕ} (hz₁ : zAt Fr u₁ R₁) (hz₂ : zAt Fr u₂ R₂) (hLR₁ : L ≤ R₁)
    (hLR₂ : L ≤ R₂) (hRT₁ : R₁ + Fr.z.length ≤ max L (topPlace β (u₁ : ℝ)) + 1)
    (hRT₂ : R₂ + Fr.z.length ≤ max L (topPlace β (u₂ : ℝ)) + 1) :
    (finalTable M tab₁ I₁ L u₁ - orbitTable Fr tab₁ I₁ L u₁) *
        (starRingEnd ℂ) (finalTable M tab₂ I₂ L u₂) =
      ∑ x : Fr.V0 × Fr.V0,
        (tab₁ (fun j => lowerWord β (u₁ + I₁ j) L)
            (Fr.frameMap ((lowFirst M).image Fr.V0 (toLetters β (digitsLF β (u₁ : ℝ)
              (R₁ + Fr.z.length) (termHeight β S u₁ L + 1 - (R₁ + Fr.z.length))))) x.1) *
          (starRingEnd ℂ) (tab₂ (fun j => lowerWord β (u₂ + I₂ j) L)
            (Fr.frameMap ((lowFirst M).image Fr.V0 (toLetters β (digitsLF β (u₂ : ℝ)
              (R₂ + Fr.z.length) (termHeight β S u₂ L + 1 - (R₂ + Fr.z.length))))) x.2))) *
        permOp (Fr.toPerm (Fr.gAct Fr.V0 (toLetters β (digitsLF β (u₁ : ℝ) (R₁ + Fr.z.length)
              (termHeight β S u₁ L + 1 - (R₁ + Fr.z.length))))))
            (Fr.toPerm (Fr.gAct Fr.V0 (toLetters β (digitsLF β (u₂ : ℝ) (R₂ + Fr.z.length)
              (termHeight β S u₂ L + 1 - (R₂ + Fr.z.length))))))
          (Fr.startVec ⟨(lowFirst M).run (toLetters β (digitsLF β (u₁ : ℝ) L (R₁ - L)) ++ Fr.z) id,
              by rw [Automaton.run_append]; exact Fr.run_z_mem _⟩
            ⟨(lowFirst M).run (toLetters β (digitsLF β (u₂ : ℝ) L (R₂ - L)) ++ Fr.z) id,
              by rw [Automaton.run_append]; exact Fr.run_z_mem _⟩) x := by
  have hβ : 1 < β := hP.2.1
  have hT₁ : R₁ + Fr.z.length ≤ termHeight β S u₁ L + 1 := by unfold termHeight; omega
  have hT₂ : R₂ + Fr.z.length ≤ termHeight β S u₂ L + 1 := by unfold termHeight; omega
  have hs₁ := upperWord_rev_split Fr hz₁ hLR₁ hT₁
  have hs₂ := upperWord_rev_split Fr hz₂ hLR₂ hT₂
  have hl₁ := legalLF_upperWord (S := S) hβ u₁ L
  have hl₂ := legalLF_upperWord (S := S) hβ u₂ L
  rw [hs₁] at hl₁
  rw [hs₂] at hl₂
  have hp₁ := padded_top (S := S) hβ u₁ L (R₁ + Fr.z.length) (by omega)
  have hp₂ := padded_top (S := S) hβ u₂ L (R₂ + Fr.z.length) (by omega)
  have key := Fr.centered_pair_eq_coeff hP hl₁ hp₁ hl₂ hp₂
    (tab₁ (fun j => lowerWord β (u₁ + I₁ j) L)) (tab₂ (fun j => lowerWord β (u₂ + I₂ j) L)) id id
  unfold finalTable orbitTable upperMap upperImage
  rw [hs₁, hs₂]
  exact key

end

end GelfondSarnak.Pisot
