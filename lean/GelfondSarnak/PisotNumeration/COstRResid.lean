import GelfondSarnak.PisotNumeration.COstRPiece
import GelfondSarnak.PisotNumeration.COstUMain
import GelfondSarnak.PisotNumeration.CTermPoly

/-!
# The exact Ostrowski resonance: the residue identity on classes modulo `s!d_α`

Paper, Proposition `c:ostrowski-resonance` (proof): "On `n ≡ c (mod Bd_α)` one has
`V_j(n) ≡ V_j(c) (mod d_α)`. Its exact circle variables are `x_l(n) = αn^l/(Bd_α)`."

* `costr_poly_identity`: `B(P(n+j) − P(j)) = ∑_{l=1}^s a_{jl} n^l` with the integers
  `a_{jl} = rowCoeff P j l`;
* `costr_pointwise`: by c:ostrowski-residue-identity (`cost_residue_identity`), for
  `n ≡ c (mod Bd_α)` and `V_j(n) ≥ 0`,
  `z_α(V_j(n)) ≡ G_{V_j(c)}(αa_{j0}/d_α + ∑_l a_{jl} x_l(n)) (mod d_α)`;
* `costrF`: the indicator on `[0,1)^s` whose Haar average defines `W_c(w)`; it is bounded by
  one, constant off a number of hyperplanes that does not depend on the shifts, the class or the
  word (`costr_F_piecewise`), and its Haar average is the volume in `Wlaw` (`costr_wlaw_haar`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset Polynomial MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-- `a_{jl} = s! [x^l] P(x + j)` exactly. -/
theorem costr_rowCoeff_q (P : Polynomial ℚ) (hP : IntegerValued P) (j l : ℕ) :
    ((rowCoeff P j l : ℤ) : ℚ) =
      (P.natDegree.factorial : ℚ) * (P.comp (X + C (j : ℚ))).coeff l := by
  obtain ⟨G, hG⟩ := costu_factorial_map P hP
  have hq : (P.natDegree.factorial : ℚ) * (P.comp (X + C (j : ℚ))).coeff l =
      (((G.comp (X + C (j : ℤ))).coeff l : ℤ) : ℚ) := by
    rw [show (((G.comp (X + C (j : ℤ))).coeff l : ℤ) : ℚ) =
        Int.castRingHom ℚ ((G.comp (X + C (j : ℤ))).coeff l) from rfl,
      ← coeff_map (Int.castRingHom ℚ), map_comp, hG, mul_comp, C_comp, coeff_C_mul]
    simp
  unfold rowCoeff; rw [hq, Int.floor_intCast]

/-- Paper: c:ostrowski-resonance. `B(P(n + j) − P(j)) = ∑_{l=1}^s a_{jl} n^l`. -/
theorem costr_poly_identity (P : Polynomial ℚ) (hP : IntegerValued P) (j n : ℕ) :
    ((P.natDegree.factorial : ℕ) : ℝ) *
        (((intEval P (n + j) : ℤ) : ℝ) - ((intEval P j : ℤ) : ℝ)) =
      ∑ l : Fin P.natDegree, ((rowCoeff P j (l + 1) : ℤ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1) := by
  have hev : ∀ x : ℚ, (P.natDegree.factorial : ℚ) * P.eval (x + j) =
      ∑ l ∈ range (P.natDegree + 1), ((rowCoeff P j l : ℤ) : ℚ) * x ^ l := by
    intro x
    have hdeg : (P.comp (X + C (j : ℚ))).natDegree ≤ P.natDegree := by
      refine natDegree_comp_le.trans ?_; rw [natDegree_X_add_C, mul_one]
    have : P.eval (x + j) = (P.comp (X + C (j : ℚ))).eval x := by simp [eval_comp]
    rw [this, eval_eq_sum_range' (n := P.natDegree + 1) (by omega), mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [costr_rowCoeff_q P hP]; ring
  have h1 := hev (n : ℚ)
  rw [sum_range_succ'] at h1
  have h0 : (P.natDegree.factorial : ℚ) * P.eval (j : ℚ) = ((rowCoeff P j 0 : ℤ) : ℚ) := by
    have := hev 0
    rw [sum_range_succ', zero_add] at this
    simpa using this
  have hq : ((P.natDegree.factorial : ℕ) : ℚ) *
      (((intEval P (n + j) : ℤ) : ℚ) - ((intEval P j : ℤ) : ℚ)) =
      ∑ l : Fin P.natDegree, ((rowCoeff P j (l + 1) : ℤ) : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
    rw [cterm_intEval_cast hP, cterm_intEval_cast hP, mul_sub]
    push_cast
    rw [h1, h0, pow_zero, mul_one, add_sub_cancel_right]
    exact (Fin.sum_univ_eq_sum_range
      (fun l => ((rowCoeff P j (l + 1) : ℤ) : ℚ) * (n : ℚ) ^ (l + 1)) _).symm
  exact_mod_cast hq

theorem costr_Vval_nat (P : Polynomial ℚ) (b : ℕ → ℕ) (j n : ℕ) :
    Vval P b j (n : ℤ) = intEval P (n + j) + b j := by
  unfold Vval intEval; push_cast; rfl

theorem costr_gres_c (d j₀ : ℕ) (r s c : ℤ) (x : ℝ) :
    Gres a d j₀ r s c x = r * c + Gres a d j₀ r s 0 x := by
  unfold Gres; ring

/-- `V_j(n) ≥ 0` for all large `n`, uniformly in the shifts. -/
theorem costr_eventually_nonneg {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) : ∃ n0 : ℕ, ∀ (b : ℕ → ℕ) (j n : ℕ), n0 ≤ n → 0 ≤ Vval P b j n := by
  have hdegP : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hdeg)]
    exact_mod_cast hdeg
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P hdegP hlc.le).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
  refine ⟨n0, fun b j n hn => ?_⟩
  rw [costr_Vval_nat]
  have h1 : 0 ≤ intEval P (n + j) := by
    unfold intEval; exact Int.floor_nonneg.2 (hn0 (n + j) (by omega))
  have h2 : (0 : ℤ) ≤ b j := by positivity
  linarith

/-- Paper: c:ostrowski-resonance (proof). On `n ≡ c (mod Bd_α)` with `V_j(n) ≥ 0`, the
residue identity reads `z_α(V_j(n))` modulo `d_α` from the exact circle variables of `n`. -/
theorem costr_pointwise (hb : Bounded a A) {j₀ : ℕ} {r s : ℤ}
    (hc : ResChoice a (dAlpha a A) j₀ r s) (P : Polynomial ℚ) (hP : IntegerValued P)
    (b : ℕ → ℕ) (j n c : ℕ) (hnc : n % (P.natDegree.factorial * dAlpha a A) = c)
    (hV : 0 ≤ Vval P b j n) :
    (z a (Vval P b j n).toNat : ℤ) ≡ Gres a (dAlpha a A) j₀ r s (Vval P b j c)
      (alpha a * Vval P b j 0 / dAlpha a A + ∑ l : Fin P.natDegree,
        (rowCoeff P j (l + 1) : ℝ) * costrParam (alpha a) P.natDegree
          (P.natDegree.factorial * dAlpha a A) n l) [ZMOD (dAlpha a A)] := by
  set d := dAlpha a A with hd
  set B := P.natDegree.factorial with hB
  have hd1 : 1 ≤ d := cost_dAlpha_pos hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hBR : (0 : ℝ) < B := by exact_mod_cast Nat.factorial_pos _
  set v := (Vval P b j n).toNat with hv
  have hvZ : (v : ℤ) = Vval P b j n := Int.toNat_of_nonneg hV
  have hvR : (v : ℝ) = ((Vval P b j n : ℤ) : ℝ) := by rw [← hvZ]; push_cast; rfl
  have h1 := cost_residue_identity hb hc v
  rw [hvR, hvZ] at h1
  -- the class
  have hmod : n ≡ c [MOD B * d] := by unfold Nat.ModEq; rw [← hnc, Nat.mod_mod]
  have hdiv := cterm_intEval_modEq P hP j d hmod
  have hVV : Vval P b j n ≡ Vval P b j c [ZMOD d] := by
    rw [costr_Vval_nat, costr_Vval_nat]
    refine Int.modEq_iff_dvd.2 ?_
    have : intEval P (c + j) + b j - (intEval P (n + j) + b j) =
        -(intEval P (n + j) - intEval P (c + j)) := by ring
    rw [this]; exact dvd_neg.2 hdiv
  have h2 : ∀ x, Gres a d j₀ r s (Vval P b j n) x ≡ Gres a d j₀ r s (Vval P b j c) x [ZMOD d] := by
    intro x
    rw [costr_gres_c d j₀ r s (Vval P b j n), costr_gres_c d j₀ r s (Vval P b j c)]
    exact (hVV.mul_left r).add_right _
  -- the circle variables
  set N : ℤ := ∑ l : Fin P.natDegree, rowCoeff P j (l + 1) *
    ⌊alpha a * (n : ℝ) ^ ((l : ℕ) + 1) / ((B * d : ℕ) : ℝ)⌋ with hN
  have hpoly := costr_poly_identity P hP j n
  have hV0 : Vval P b j 0 = intEval P j + b j := by
    have := costr_Vval_nat P b j 0
    simpa using this
  have h3 : alpha a * ((Vval P b j n : ℤ) : ℝ) / d =
      (alpha a * Vval P b j 0 / d + ∑ l : Fin P.natDegree,
        (rowCoeff P j (l + 1) : ℝ) * costrParam (alpha a) P.natDegree (B * d) n l) + N := by
    have hdiff : ((Vval P b j n : ℤ) : ℝ) - ((Vval P b j 0 : ℤ) : ℝ) =
        (((intEval P (n + j) : ℤ) : ℝ) - ((intEval P j : ℤ) : ℝ)) := by
      rw [costr_Vval_nat, hV0]; push_cast; ring
    have hsum : ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) *
        costrParam (alpha a) P.natDegree (B * d) n l + (N : ℝ) =
        ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) *
          (alpha a * (n : ℝ) ^ ((l : ℕ) + 1) / ((B * d : ℕ) : ℝ)) := by
      rw [hN, Int.cast_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [Int.cast_mul, costrParam, ← mul_add, Int.fract_add_floor]
    have hsum2 : ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) *
          (alpha a * (n : ℝ) ^ ((l : ℕ) + 1) / ((B * d : ℕ) : ℝ)) =
        alpha a / (B * d) * ∑ l : Fin P.natDegree,
          ((rowCoeff P j (l + 1) : ℤ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1) := by
      rw [mul_sum]; push_cast
      refine sum_congr rfl fun l _ => ?_
      ring
    rw [add_assoc, hsum, hsum2, ← hpoly, ← hdiff]
    field_simp
    ring
  have h4 : Gres a d j₀ r s (Vval P b j c) (alpha a * ((Vval P b j n : ℤ) : ℝ) / d) =
      Gres a d j₀ r s (Vval P b j c) (alpha a * Vval P b j 0 / d + ∑ l : Fin P.natDegree,
        (rowCoeff P j (l + 1) : ℝ) * costrParam (alpha a) P.natDegree (B * d) n l) := by
    rw [h3]
    exact costr_per_int (fun x => costu_Gres_periodic hb x) _ N
  exact h1.trans ((h2 _).trans (by rw [h4]))

end GelfondSarnak.PisotNumeration.COst
