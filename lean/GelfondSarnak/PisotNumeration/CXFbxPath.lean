import GelfondSarnak.PisotNumeration.CXFbxBranch
import GelfondSarnak.PisotNumeration.CXFbxGen

/-!
# The path bounds of one box from the path expansions

Paper, proof of Theorem `c:full-automata` ("Theorem `c:matrix-cube` and weight transfer give
[...]"): the path bounds `CXFbxPathI`, `CXFbxPathII` of one box at a fixed `ε` follow from
expansions of the halved summand into slots (`CXFbxCExp`, `CXFbxOExp`) at every window parameter
set (`cxfbx_pathI_of`, `cxfbx_pathII_of`); bounds of the numbers of two-sided paths
(`cxfbx_card_N`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata
  GelfondSarnak.Transfer Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Paper: proof of c:full-automata, the Type I path bound from centred expansions at every
window parameter set. -/
theorem cxfbx_pathI_of (hβ : 1 < β) (sh : CSampLocalShape β) (hng : sh.ng = 1) (hnS : sh.nS = 1)
    (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : ℝ → ℝ → Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ) (D : ℕ → ℂ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hPpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0) (ε Pm : ℝ)
    (hexp : ∀ (N : ℝ) (Jt Jm : ℕ), CXFcmWin sh ε N Jt Jm →
      CXFbxCExp β Nm (LV ε N sh.g₀) ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
        (fun v => (1 / 2 : ℂ) * D v) Pm) :
    CXFbxPathI sh Nm Rep LV D P en ε Pm := by
  intro N Jt Jm hwin b Q₀ m hm Y A err J hY hA herr hJ hlow hdep hrep hbox
  exact cxfbx_boxI hβ sh hng hnS Nm Rep (LV ε N) (LV ε N sh.g₀) (fun _ _ => rfl) D P hPI hPpos
    b Q₀ m hm en hen ε N Jt Jm (hexp N Jt Jm hwin) hY hA herr J hJ hlow hdep hrep hbox

/-- Paper: proof of c:full-automata, the Type II path bound from a centred expansion in the
distinguished group and an ordinary one in the other group, at every window parameter set. -/
theorem cxfbx_pathII_of (hβ : 1 < β) (sh : CSampLocalShape β) (hng : sh.ng = 2)
    (hnS : sh.nS = 1) (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : ℝ → ℝ → Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ)
    (LVo : ℝ → ℝ → CXFnwFactors nτ Q → ℝ → ℂ)
    (ho : ∀ ε N i, i ≠ sh.g₀ → ∀ F x, LV ε N i F x = LVo ε N F x)
    (hconj : ∀ ε N F x, LV ε N sh.g₀ (cxfbxConjF F) x = conj (LV ε N sh.g₀ F x))
    (D : ℕ → ℂ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hPpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0) (ε Pc Po : ℝ)
    (hexpc : ∀ (N : ℝ) (Jt Jm : ℕ), CXFcmWin sh ε N Jt Jm →
      CXFbxCExp β Nm (LV ε N sh.g₀) ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
        (fun v => (1 / 2 : ℂ) * D v) Pc)
    (hexpo : ∀ (N : ℝ) (Jt Jm : ℕ), CXFcmWin sh ε N Jt Jm →
      CXFbxOExp β (LVo ε N) ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
        (fun v => (1 / 2 : ℂ) * D v) Po) :
    CXFbxPathII sh Nm Rep LV D P en ε (Po * Pc) := by
  intro N Jt Jm hwin b Q₀ m₁ m₂ hm₁ hm₂ Y A err J hY hA herr hJ hlow hdep hrep hbox
  exact cxfbx_boxII hβ sh hng hnS Nm Rep (LV ε N) (LV ε N sh.g₀) (LVo ε N) (fun _ _ => rfl)
    (ho ε N) (hconj ε N) D P hPI hPpos b Q₀ m₁ m₂ hm₁ hm₂ en hen ε N Jt Jm
    (hexpc N Jt Jm hwin) (hexpo N Jt Jm hwin) hY hA herr J hJ hlow hdep hrep hbox

theorem cxfbx_card_N (hfin : (caps β).Finite) (n₀ n : ℕ) (h : n₀ + 2 ≤ n) :
    (Fintype.card (CXFbxNPath Q hfin n₀) : ℝ) ≤
      (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ n := by
  simp only [CXFbxNPath, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  push_cast
  set T : ℝ := ((cfcmpTriples (Q := Q) hfin).card : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have h1 : T * (T ^ n₀ * T) = T ^ (n₀ + 2) := by ring
  rw [h1]
  calc T ^ (n₀ + 2) ≤ (T + 1) ^ (n₀ + 2) := pow_le_pow_left₀ hT (by linarith) _
    _ ≤ (T + 1) ^ n := pow_le_pow_right₀ (by linarith) h

/-- The window counts are bounded in terms of `ε` only. -/
theorem cxfbx_win_bound (sh : CSampLocalShape β) {ε N : ℝ} {Jt Jm : ℕ}
    (hwin : CXFcmWin sh ε N Jt Jm) :
    Jt ≤ ⌊sh.Lstar * (2 / ε) + 1⌋₊ ∧ Jm ≤ ⌊sh.Lstar * (2 / (ε * csampNu β)) + 1⌋₊ :=
  ⟨Nat.le_floor hwin.1.2.2.2.2.2.2, Nat.le_floor hwin.2.2.2.2.2⟩

end GelfondSarnak.PisotNumeration
