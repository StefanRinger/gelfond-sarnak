import GelfondSarnak.PisotNumeration.CTermRayHyper
import GelfondSarnak.PisotNumeration.CTermRayLaw

/-!
# Lemma `c:ray-tori`

Paper, Lemma `c:ray-tori`: the representation `A^{−R}ω/(cD₀) = (a + Uα)/M` with
`M = C_{β,c}D₀N_β^R` and entries `O(β^{2R})`, the common torus on classes modulo `s!M`, the
class laws, and the hyperplane statement for the terminal tables.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Polynomial

/-- Paper: c:ray-tori, the hyperplane statement: the terminal tables pull back to functions on
the common torus that are constant off at most `H^C` affine hyperplanes, `H = β^w`. -/
theorem cterm_ray_tori_hyper {β : ℝ} [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (c : ℝ)
    (hc0 : 0 < c) (Cβc : ℕ) (Csize : ℝ)
    (hbound : ∀ D R : ℕ, 0 < D → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D * cTermNβ β ^ R : ℕ)) →
      ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
      (St : CTermSetup β M), St.c = c → (P : Polynomial ℚ) → IntegerValued P →
      P.natDegree = St.s →
      ∃ C : ℝ, ∀ (w : ℕ), 1 ≤ w → ∀ (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
        (∀ k, physPoint β (-((1 / c) / ((St.D0 : ℝ) * β ^ (St.R w)))) k =
          ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) /
            (Cβc * St.D0 * cTermNβ β ^ (St.R w) : ℕ)) →
        ∀ (A : Fin St.s → ℤ), (∀ n : ℕ, ((St.s.factorial : ℕ) : ℚ) *
            (P.eval (n : ℚ) - P.eval 0) = ∑ l : Fin St.s, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) →
          ∀ (b : ℤ) (u : ℕ) (tab : TermTable β S St.h₀) (V : Finset (S → S)) (t : ℕ),
            CTermPiecewise (fun θ => St.table tab V t w
              (cTermTorusPt a U (Cβc * St.D0 * cTermNβ β ^ (St.R w)) (intEval P u + b)
                (intEval P 0 + b) A θ)) ((β ^ w) ^ C) := by
  intro S _ _ M St hSc P hPint hdeg
  have hβ : 1 < β := hP.2.1
  have hd : 1 ≤ dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  obtain ⟨A₀, hA₀1, hA₀⟩ := Amul_iterate_abs_le (β := β)
  obtain ⟨Q, -, -, hQ⟩ := cterm_shift_coeffs P hPint 0
  set Amax : ℝ := ∑ l ∈ range St.s, |((Q.coeff (l + 1) : ℤ) : ℝ)| with hAmax
  set K0 : ℝ := ((St.s * (dimP β - 1) : ℕ) : ℝ) * (St.D0 * (|Csize| * Amax)) with hK0
  set G : ℝ := A₀ * β ^ 2 with hG
  have hG1 : 1 ≤ G := by
    rw [hG]; have : 1 ≤ β ^ 2 := one_le_pow₀ hβ.le; nlinarith
  have hK00 : 0 ≤ K0 := by positivity
  obtain ⟨C, hC⟩ := cterm_card_bound hβ (dimP β) St.h₀ (cTermA3 β St.s) ⌊β⌋₊ hd hG1 hK00
  refine ⟨C, fun w hw a U hrep A hA b u tab V t => ?_⟩
  -- the coefficients `a_{0l}` are those of `s!P`
  have hQ' : ∀ n : ℕ, ((St.s.factorial : ℕ) : ℚ) * (P.eval (n : ℚ) - P.eval 0) =
      ∑ l : Fin St.s, ((Q.coeff ((l : ℕ) + 1) : ℤ) : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
    intro n
    have h := hQ n
    rw [Fin.sum_univ_eq_sum_range (fun i => ((Q.coeff (i + 1) : ℤ) : ℚ) * (n : ℚ) ^ (i + 1)),
      hdeg] at h
    rw [Fin.sum_univ_eq_sum_range (fun i => ((Q.coeff (i + 1) : ℤ) : ℚ) * (n : ℚ) ^ (i + 1))]
    simpa using h
  have hAeq := cterm_coeffs_unique A (fun l => Q.coeff ((l : ℕ) + 1))
    (fun n => (hA n).symm.trans (hQ' n))
  have hAb : ∀ l : Fin St.s, |(A l : ℝ)| ≤ Amax := by
    intro l
    rw [hAeq]
    exact Finset.single_le_sum (f := fun l : ℕ => |((Q.coeff (l + 1) : ℤ) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 l.2)
  have hD0 : 0 < St.D0 := St.Fr.D0_pos (Nat.succ_pos _)
  have hUb := hbound St.D0 (St.R w) hD0 a U hrep
  -- the affine family
  set M' : ℕ := Cβc * St.D0 * cTermNβ β ^ (St.R w)
  set x0 : Fin (dimP β) → ℝ := fun k => (a k : ℝ) * ((intEval P u + b : ℤ) : ℝ) / M' +
    (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * ((intEval P 0 + b : ℤ) : ℝ) / M' with hx0
  set Vv : Fin (dimP β) → (Fin St.s × Fin (dimP β - 1)) → ℝ :=
    fun k lp => (U k lp.2 : ℝ) * (A lp.1 : ℝ) with hVv
  have hx : ∀ θ, cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ =
      ctermXa x0 Vv θ := fun θ => rfl
  simp only [hx]
  set Vmax : ℝ := |Csize| * β ^ (2 * St.R w) * Amax with hVmax
  have hVb : ∀ k i, |Vv k i| ≤ Vmax := by
    intro k i
    rw [hVv, hVmax]
    simp only
    rw [abs_mul]
    have h1 : |(U k i.2 : ℝ)| ≤ |Csize| * β ^ (2 * St.R w) :=
      (hUb k i.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    exact mul_le_mul h1 (hAb i.1) (abs_nonneg _) (by positivity)
  set W : ℝ := (Fintype.card (Fin St.s × Fin (dimP β - 1)) : ℝ) *
    (St.D0 * (A₀ ^ St.R w * Vmax)) with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ A₀ := by linarith
    positivity
  have hWeq : W = K0 * G ^ ((cTermA3 β St.s + 1) * w) := by
    rw [hW, hK0, hG, hVmax, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hR : St.R w = (cTermA3 β St.s + 1) * w := rfl
    rw [hR, mul_pow, ← pow_mul]
    push_cast
    ring
  refine cterm_piecewise_of_signs _ (St.fam x0 Vv w (cTermA3 β St.s * w + w + 1)) _ ?_
    fun θ hθ θ' hθ' hs => St.table_signs hβ (hSc ▸ hc0) tab V t w hw x0 Vv hθ hθ' hs
  refine (St.fam_card x0 Vv w _ W hW0 fun l _ k => St.bw_le hA₀1 hA₀ Vv Vmax hVb w l k).trans ?_
  rw [hWeq]
  have := hC w hw
  push_cast at this ⊢
  exact this

/-- Paper: c:ray-tori. -/
theorem cTermRayTori_holds : CTermRayTori := by
  intro β _ hP _ c hc hc0
  obtain ⟨Cβc, Csize, hC, h123⟩ := cterm_ray_tori_rep hP c hc hc0
  refine ⟨Cβc, Csize, hC, h123, ?_⟩
  refine cterm_ray_tori_hyper hP c hc0 Cβc Csize fun D R hD a U hrep k p => ?_
  obtain ⟨a', U', h1, -, h3, -⟩ := h123 D R hD
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hM : 0 < Cβc * D * cTermNβ β ^ R :=
    Nat.mul_pos (Nat.mul_pos hC hD) (pow_pos (calgNβ_pos (β := β) hβ0) R)
  rw [cterm_rep_unique hM _ a a' U U' hrep h1]
  exact h3 k p

end GelfondSarnak.PisotNumeration
