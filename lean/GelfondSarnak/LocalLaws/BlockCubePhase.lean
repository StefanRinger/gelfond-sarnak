import GelfondSarnak.LocalLaws.BlockCubeFact

/-!
# Block cube: the phase of a successful centre

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`: at a successful centre the
two moved external vertices of each stream share their window word, so their score changes
cancel; the reference vertices change from the patterns `e₀, e₁` to `e₂, e₃`, so the block
factor of the move is `e(θ₀ d)` with the defect
`d = (iso e₃ - iso e₁) - (iso e₂ - iso e₀)`, and the class average has modulus
`|cos(π θ₀ d)| ≤ exp(-2 ‖θ₀ d‖²)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

variable {R : ℕ}

/-- The defect of the patterns. -/
def bcDef (m : ℕ) (F : (Fin m → ℕ) → ℤ) (p : BcPar) : ℤ :=
  (blockIso m F (p.e 3) - blockIso m F (p.e 1)) - (blockIso m F (p.e 2) - blockIso m F (p.e 0))

lemma bc_supp_zero {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (i : Fin 4) (j : ℕ)
    (hj : ¬ (κ ≤ j + p.E ∧ j < κ + p.E)) : bcPat κ (p.e i) j = 0 := by
  by_contra h
  have := hp.supp i _ h
  omega

/-- The reference score changes. -/
lemma bc_ref_delta {m : ℕ} (F : (Fin m → ℕ) → ℤ) {W : ℕ} {p : BcPar} {κ : ℕ}
    (hp : BcOK m p κ) (hW : κ + 1 + p.E + m ≤ W) {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ}
    (hF : bcFw p κ (bcD c u)) :
    bcDelta m F W c u (bcVec κ) 0 false = blockIso m F (p.e 2) - blockIso m F (p.e 0) ∧
    bcDelta m F W c u (bcVec κ) 0 true = blockIso m F (p.e 3) - blockIso m F (p.e 1) := by
  have hκ := hp.hκ; have hEE := hp.hEE
  obtain ⟨m0, m1, _⟩ := bc_fw_move hp hF
  have key : ∀ (b : Bool) (i₀ i₁ : Fin 4),
      (∀ j, κ - p.E₁ ≤ j → j < κ + p.E₁ → bcD c u 0 b j = bcPat κ (p.e i₀) j) →
      (∀ j, bcD c (fibShift u (bcVec κ)) 0 b j =
        COst.costkRepl (bcD c u 0 b) (bcPat κ (p.e i₁)) (κ - p.E₁) (κ + p.E₁) j) →
      bcDelta m F W c u (bcVec κ) 0 b = blockIso m F (p.e i₁) - blockIso m F (p.e i₀) := by
    intro b i₀ i₁ hold hnew
    unfold bcDelta
    refine bc_score_iso F W (E := p.E) (k := κ + 1) (hp.supp i₀) (hp.supp i₁) (by omega) hW
      (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i hi => ?_)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [bc_FD_succ, hold j (by omega) (by omega)]
      unfold bcPat; congr 1; push_cast; ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [bc_FD_succ, hnew, bc_repl_in (by omega) (by omega)]
      unfold bcPat; congr 1; push_cast; ring
    · rcases i with _ | j
      · rw [bc_FD_zero, bc_FD_zero]
      · rw [bc_FD_succ, bc_FD_succ, hnew]
        by_cases hw : κ - p.E₁ ≤ j ∧ j < κ + p.E₁
        · rw [bc_repl_in hw.1 hw.2, hold j hw.1 hw.2, bc_supp_zero hp _ j (by omega),
            bc_supp_zero hp _ j (by omega)]
        · rw [bc_repl_out hw]
  exact ⟨key false 0 2 hF.1 m0, key true 1 3 hF.2.1 m1⟩

/-- The external score changes cancel. -/
lemma bc_ext_delta {m : ℕ} (F : (Fin m → ℕ) → ℤ) (W : ℕ) {p : BcPar} {κ : ℕ}
    (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ} (hF : bcFw p κ (bcD c u))
    (s : Fin (R + 1)) (hs : s ≠ 0) :
    bcDelta m F W c u (bcVec κ) s true = bcDelta m F W c u (bcVec κ) s false := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'; have hUm := hp.hUm
  obtain ⟨_, _, m2⟩ := bc_fw_move hp hF
  obtain ⟨W', hW'⟩ := (hF.2.2 s hs).2
  have hm2 := m2 s hs W' hW'
  unfold bcDelta
  refine bc_score_pair F W (lo := κ - p.U' + 1) (hi := κ + p.U' + 1)
    (fun i hi => ?_) (fun i hi => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · rcases i with _ | j
    · rw [bc_FD_zero, bc_FD_zero]
    · rw [bc_FD_succ, bc_FD_succ, hm2, bc_repl_out (by omega)]
  · rcases i with _ | j
    · rw [bc_FD_zero, bc_FD_zero]
    · rw [bc_FD_succ, bc_FD_succ, hm2, bc_repl_out (by omega)]
  · rcases i with _ | j
    · rw [bc_FD_zero, bc_FD_zero]
    · rw [bc_FD_succ, bc_FD_succ]
      exact ((hF.2.2 s hs).1 j (by omega) (by omega)).symm
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [bc_FD_succ, bc_FD_succ, hm2, hm2, bc_repl_in (by omega) (by omega),
      bc_repl_in (by omega) (by omega)]

/-- Paper: cllt:blockcube. The block factor of the forward move is `e(θ₀ d)`. -/
theorem bc_phase {m : ℕ} (F : (Fin m → ℕ) → ℤ) {W : ℕ} {p : BcPar} {κ : ℕ}
    (hp : BcOK m p κ) (hW : κ + 1 + p.E + m ≤ W) (θ : Fin (R + 1) → ℝ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (hF : bcFw p κ (bcD c u)) :
    bcBlk m F W θ c u (bcVec κ) = eR (θ 0 * (bcDef m F p : ℝ)) := by
  obtain ⟨hf, ht⟩ := bc_ref_delta F hp hW hF
  unfold bcBlk
  rw [Fin.prod_univ_succ, hf, ht]
  rw [prod_eq_one fun s _ => by
    rw [bc_ext_delta F W hp hF s.succ (Fin.succ_ne_zero s), sub_self, mul_zero]; simp [eR]]
  rw [mul_one]
  unfold bcDef
  congr 2
  push_cast; ring

/-- Paper: cllt:blockcube. The class average at a successful centre. -/
theorem bc_avg {m : ℕ} (F : (Fin m → ℕ) → ℤ) {W : ℕ} {p : BcPar} {κ : ℕ}
    (hp : BcOK m p κ) (hW : κ + 1 + p.E + m ≤ W) (θ : Fin (R + 1) → ℝ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (hF : bcFw p κ (bcD c u)) :
    ‖(((bcCls p κ c u).card : ℂ))⁻¹ * ∑ a ∈ bcCls p κ c u, bcBlk m F W θ c u a‖ ≤
      Real.exp (-2 * distZ (θ 0 * (bcDef m F p : ℝ)) ^ 2) := by
  have hcls : bcCls p κ c u = {0, bcVec κ} := by
    unfold bcCls; rw [ite_eq_left_of_eq_true _ _ (eq_true hF)]
  have hne : (0 : Fin 3 → ℤ) ∉ ({bcVec κ} : Finset (Fin 3 → ℤ)) := by
    rw [mem_singleton]; exact fun h => bc_vec_ne κ h.symm
  rw [hcls, sum_insert hne, sum_singleton, card_insert_of_notMem hne, card_singleton,
    bc_blk_zero, bc_phase F hp hW θ hF]
  rw [norm_mul, norm_inv]
  have : ‖((1 + 1 : ℕ) : ℂ)‖ = 2 := by norm_num
  rw [this, inv_mul_eq_div]
  exact ccube_half_norm_le _

end GelfondSarnak.LocalLaws
