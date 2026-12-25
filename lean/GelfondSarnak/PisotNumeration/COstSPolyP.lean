import GelfondSarnak.PisotNumeration.COstSBad
import GelfondSarnak.PisotNumeration.COstSStatement
import GelfondSarnak.PisotNumeration.CSmp4Int
import GelfondSarnak.PisotNumeration.CSmp4Err
import GelfondSarnak.PisotNumeration.CSmp4RepAux

/-!
# Ostrowski sampling: the copies of the fixed polynomial

Paper, proof of Proposition `c:ostrowski-sampling`: the copies `R_ij(z) = P(m_i z + j) + b_j`
of the fixed integer-valued `P` (`B_p P = ∑ a_l X^l`, `costsPP`) at integer points `z ≥ A₀`
with `m_i A₀ ≥ x₀` are nonnegative integers, monotone in `z`, with increments `≤ 2 C_R x^s`.

* `costs_floor_intCast`: `⌊(w : ℝ)⌋₊ = w.toNat`;
* `costs_VR_int`: `R_ij(z) = P(m_i z + j) + b_j` as an integer;
* `costs_VN_spec`: positivity, integrality and the natural value;
* `costs_VN_mono`, `costs_VN_incr`: monotonicity and the increment bound.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- The polynomial parameters of the copies of `P` with multipliers `mm`. -/
def costsPP (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (jstar : Fin S.card)
    (υ Lstar sB C₁ : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (b : ℕ → ℕ)
    (mm : Fin ng → ℤ) (hmm : ∀ i, mm i ≠ 0) :
    COstSPoly (costsShape P.natDegree hP1 ng hng S.card jstar υ Lstar sB C₁ hυ hL) where
  cf := csmp4A P
  Bp := csmp4Bp P
  Bp_pos := (csmp4Bp_pos P).ne'
  lead_ne := (csmp4_A_pos hlead).ne'
  jj := ccharEnum S
  bsh := b
  mm := mm
  mm_ne := hmm

theorem costs_floor_intCast (w : ℤ) : ⌊(w : ℝ)⌋₊ = w.toNat := by
  rw [← Int.floor_toNat, Int.floor_intCast]

/-- The nonnegativity threshold of `P`. -/
theorem costs_P_pos (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x' :=
  csmp4_polyR_mono hP1 (csmp4Bp_pos P) (csmp4_A_pos hlead)

section copies

variable {sh : COstLShape} (pp : COstSPoly sh) {P : Polynomial ℚ}

/-- At an integer point, `R_ij(z) = P(m_i z + j) + b_j` is an integer. -/
theorem costs_VR_int (hss : sh.s = P.natDegree) (hcf : pp.cf = csmp4A P)
    (hBp : pp.Bp = csmp4Bp P) (hPI : IntegerValued P) (i : Fin sh.ng) (j : Fin sh.nS) (z : ℤ)
    (hz : 0 ≤ pp.mm i * z + pp.jj j) :
    costsVR pp i j (z : ℝ) =
      ((intEval P (pp.mm i * z + pp.jj j).toNat + pp.bsh (pp.jj j) : ℤ) : ℝ) := by
  unfold costsVR
  have hn : (((pp.mm i * z + pp.jj j).toNat : ℕ) : ℝ) = (pp.mm i : ℝ) * z + pp.jj j := by
    have : (((pp.mm i * z + pp.jj j).toNat : ℕ) : ℤ) = pp.mm i * z + pp.jj j :=
      Int.toNat_of_nonneg hz
    have h2 : ((((pp.mm i * z + pp.jj j).toNat : ℕ) : ℤ) : ℝ) =
        ((pp.mm i * z + pp.jj j : ℤ) : ℝ) := by rw [this]
    push_cast at h2
    exact h2
  push_cast
  rw [csmp4_intEval_eq hPI, hn, hss, hcf, hBp]

/-- Positivity, integrality and the natural value of the copies. -/
theorem costs_VN_spec (hss : sh.s = P.natDegree) (hcf : pp.cf = csmp4A P)
    (hBp : pp.Bp = csmp4Bp P) (hPI : IntegerValued P) {x₀ : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (i : Fin sh.ng) (j : Fin sh.nS) (z : ℤ) (hz : 0 ≤ pp.mm i * z + pp.jj j)
    (hzx : x₀ ≤ (pp.mm i : ℝ) * z + pp.jj j) :
    0 ≤ costsVR pp i j (z : ℝ) ∧ ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j (z : ℝ) ∧
      costsVN pp i j z = (intEval P (pp.mm i * z + pp.jj j).toNat + pp.bsh (pp.jj j)).toNat := by
  have hnn : 0 ≤ costsVR pp i j (z : ℝ) := by
    unfold costsVR
    rw [hss, hcf, hBp]
    exact add_nonneg (hx₀ _ hzx) (Nat.cast_nonneg _)
  have hint := costs_VR_int pp hss hcf hBp hPI i j z hz
  have hw0 : 0 ≤ intEval P (pp.mm i * z + pp.jj j).toNat + pp.bsh (pp.jj j) := by
    have : (0 : ℝ) ≤ ((intEval P (pp.mm i * z + pp.jj j).toNat + pp.bsh (pp.jj j) : ℤ) : ℝ) :=
      hint ▸ hnn
    exact_mod_cast this
  have hVN : costsVN pp i j z = (intEval P (pp.mm i * z + pp.jj j).toNat +
      pp.bsh (pp.jj j)).toNat := by
    unfold costsVN
    rw [hint, costs_floor_intCast]
  refine ⟨hnn, ?_, hVN⟩
  rw [hVN, hint]
  have : (((intEval P (pp.mm i * z + pp.jj j).toNat + pp.bsh (pp.jj j)).toNat : ℕ) : ℤ) =
      intEval P (pp.mm i * z + pp.jj j).toNat + pp.bsh (pp.jj j) := Int.toNat_of_nonneg hw0
  exact_mod_cast this

/-- Monotonicity of the natural values along `z ≥ A₀`. -/
theorem costs_VN_mono (hss : sh.s = P.natDegree) (hcf : pp.cf = csmp4A P)
    (hBp : pp.Bp = csmp4Bp P) {x₀ : ℝ}
    (hx₀ : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (i : Fin sh.ng) (j : Fin sh.nS) (A₀ : ℤ) (hm : 0 ≤ pp.mm i)
    (hzx : x₀ ≤ (pp.mm i : ℝ) * A₀ + pp.jj j) :
    Monotone (fun n : ℕ => costsVN pp i j (A₀ + n)) := by
  intro n n' hnn'
  simp only
  unfold costsVN
  refine Nat.floor_le_floor ?_
  unfold costsVR
  rw [hss, hcf, hBp]
  have hm' : (0 : ℝ) ≤ pp.mm i := by exact_mod_cast hm
  have h1 : (pp.mm i : ℝ) * A₀ ≤ (pp.mm i : ℝ) * ((A₀ + n : ℤ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hm'
  have h2 : (pp.mm i : ℝ) * ((A₀ + n : ℤ) : ℝ) ≤ (pp.mm i : ℝ) * ((A₀ + n' : ℤ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by
      have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
      linarith) hm'
  have := hx₀ _ _ (by linarith) (by linarith : (pp.mm i : ℝ) * ((A₀ + n : ℤ) : ℝ) + pp.jj j ≤
    (pp.mm i : ℝ) * ((A₀ + n' : ℤ) : ℝ) + pp.jj j)
  linarith

/-- The increment bound: `R(z') − R(z) ≤ 2 C_R x'^s` for `1 ≤ x ≤ x'`. -/
theorem costs_VN_incr (hss : sh.s = P.natDegree) (hcf : pp.cf = csmp4A P)
    (hBp : pp.Bp = csmp4Bp P) {x₀ CR : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤ CR * x ^ P.natDegree)
    (i : Fin sh.ng) (j : Fin sh.nS) (z z' : ℤ) (hzx : x₀ ≤ (pp.mm i : ℝ) * z + pp.jj j)
    (hz1 : 1 ≤ (pp.mm i : ℝ) * z + pp.jj j)
    (hzz : (pp.mm i : ℝ) * z + pp.jj j ≤ (pp.mm i : ℝ) * z' + pp.jj j)
    (hv : ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j (z : ℝ))
    (hv' : ((costsVN pp i j z' : ℕ) : ℝ) = costsVR pp i j (z' : ℝ)) :
    costsVN pp i j z' ≤ costsVN pp i j z +
      ⌊2 * CR * ((pp.mm i : ℝ) * z' + pp.jj j) ^ P.natDegree⌋₊ := by
  set x := (pp.mm i : ℝ) * z + pp.jj j with hx
  set x' := (pp.mm i : ℝ) * z' + pp.jj j with hx'
  have hb : costsVR pp i j (z : ℝ) = csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x +
      pp.bsh (pp.jj j) := by unfold costsVR; rw [hss, hcf, hBp]
  have hb' : costsVR pp i j (z' : ℝ) = csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x' +
      pp.bsh (pp.jj j) := by unfold costsVR; rw [hss, hcf, hBp]
  have hp0 := hx₀ x hzx
  have hp0' := hx₀ x' (hzx.trans hzz)
  have h1 := hCR x hz1
  have h2 := hCR x' (hz1.trans hzz)
  have hxs : x ^ P.natDegree ≤ x' ^ P.natDegree := pow_le_pow_left₀ (by linarith) hzz _
  have hCR0 : 0 ≤ CR := by
    have : 0 ≤ CR * x ^ P.natDegree := (abs_nonneg _).trans h1
    have hx0 : 0 < x ^ P.natDegree := by positivity
    by_contra h; push Not at h; nlinarith
  have hdiff : costsVR pp i j (z' : ℝ) ≤ costsVR pp i j (z : ℝ) +
      2 * CR * x' ^ P.natDegree := by
    rw [hb, hb']
    rw [abs_of_nonneg hp0] at h1
    rw [abs_of_nonneg hp0'] at h2
    nlinarith
  have hD : ((costsVN pp i j z' - costsVN pp i j z : ℕ) : ℝ) ≤ 2 * CR * x' ^ P.natDegree := by
    rcases le_or_gt (costsVN pp i j z') (costsVN pp i j z) with h | h
    · have hx'0 : 0 ≤ x' ^ P.natDegree := pow_nonneg (by linarith) _
      rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact mul_nonneg (by linarith) hx'0
    · rw [Nat.cast_sub h.le, hv, hv']; linarith
  have := Nat.le_floor hD
  omega

end copies

end GelfondSarnak.PisotNumeration.COst
