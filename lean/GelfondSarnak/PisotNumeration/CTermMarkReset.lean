import GelfondSarnak.PisotNumeration.CTermMarkH
import GelfondSarnak.PisotNumeration.CTermStatement
import GelfondSarnak.Pisot.ResetBox
import GelfondSarnak.Pisot.FrameExists

/-!
# The three low requirements as box trials

Paper, Lemma `c:marker-failure` (proof).  The marker test at the level `l` is the box test of
the point `p_{l+J₀}(v/c)` (for `l + J₀ ≤ R`), and by Lemma `c:marker` with the reset word
(`resetBox`, applied to `ω = ρ^{rev}`, `ρ = 0^{g₀}z` low first) a box test at the level `h`
forces the reset `ρ` with lowest place `h − J₀' − K − |ρ|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:terminal. The marker test is the box test at the level `l + J₀`. -/
theorem cterm_marker_iff (hβ : 1 < β) (B : CTermBox β) {D : ℕ} (hD : 0 < D) {R l : ℕ}
    (hl : l + B.J₀ ≤ R) (c v : ℝ) :
    cTermMarkerTest B D R l (cTermPt β c D R v) ↔
      ∀ k, dZ (ctermY β (v / c) (l + B.J₀) k - B.P k) < B.ε := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h := physPoint_level_scaled hβ (v / c) hD' hl
  unfold cTermMarkerTest boxTest cTermPt ctermY
  rw [h, Nat.sub_sub]
  rfl

theorem cterm_legal_append_zeros (hβ : 1 < β) {l : List ℕ} (hl : Legal β l) (n : ℕ) :
    Legal β (l ++ List.replicate n 0) := by
  unfold Legal
  rw [legalFrom_append]
  exact ⟨hl, legalFrom_zeros (by linarith) (capAfter_mem l 1 one_pos le_rfl hl).1 n⟩

theorem cterm_rho_reverse_legal (hβ : 1 < β) {S : Type} [Fintype S] [DecidableEq S]
    {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) :
    Legal β (cTermRho Fr).reverse := by
  unfold cTermRho
  rw [List.reverse_append, List.reverse_replicate]
  exact cterm_legal_append_zeros hβ Fr.legal _

/-- Paper: c:marker (with the reset word), used in c:marker-failure. A box test at the level
`h` forces the reset word `ρ = 0^{g₀}z` at the lowest place `h − J₀' − K − |ρ|`. -/
theorem cterm_reset_trial (hW : WeakFiniteness) (hP : IsPisot β) {S : Type} [Fintype S]
    [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) :
    ∃ (K J₀ : ℕ) (p : Fin (dimP β) → ℝ) (ε : ℝ), 0 < ε ∧
      ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ + K + (cTermRho Fr).length ≤ h →
        (∀ k, dZ (ctermY β x h k - p k) < ε) →
          cTermResetAt β (cTermRho Fr) x (h - J₀ - K - (cTermRho Fr).length) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨K, J₀, t, v, ε, -, hε, -, -, -, hbox⟩ := resetBox hW hP (cterm_rho_reverse_legal hβ Fr)
  refine ⟨K, J₀, physPoint β (-(t + v / β ^ J₀)), ε, hε, fun x hx h hh htest => ?_⟩
  have hJh : J₀ ≤ h := by omega
  obtain ⟨-, -, -, hdg⟩ := hbox x hx h hJh
    (fun k => round (ctermY β x h k - physPoint β (-(t + v / β ^ J₀)) k)) (fun k => htest k)
  unfold cTermResetAt digitsLF
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  rw [List.getElem_map, List.getElem_range]
  have hil : h - J₀ - K - (cTermRho Fr).length + i < h - J₀ := by omega
  rw [digitAt_eq_dg hβ hx hil]
  have hj : h - J₀ - 1 - (h - J₀ - K - (cTermRho Fr).length + i) <
      (List.replicate K 0 ++ (cTermRho Fr).reverse).length := by
    simp only [List.length_append, List.length_replicate, List.length_reverse]
    omega
  rw [hdg _ hj, List.get_eq_getElem, List.getElem_append_right (by simp; omega),
    List.getElem_reverse]
  congr 1
  simp only [List.length_replicate]
  omega

end GelfondSarnak.PisotNumeration
