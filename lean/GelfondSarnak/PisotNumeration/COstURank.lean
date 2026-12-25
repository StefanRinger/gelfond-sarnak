import GelfondSarnak.PisotNumeration.CTermPoly
import GelfondSarnak.PisotNumeration.COstStatement

/-!
# Independence of the rows `a_{jl}` (Paper, c:ostrowski-resonance)

For an integer-valued `P` of degree `s ≥ 1` the coefficients `a_{jl}` of `s!(P(X + j) - P(j))`
are `a_{jl} = s! (Δ_l P)(j)` with the Hasse derivatives `Δ_l P` of degree `s - l`
(`costu_rowCoeff_cast`). The functional `ψ(f) = ∑_{j ∈ S} v_j f(j)` vanishing on
`Δ_1 P, …, Δ_s P` vanishes on all polynomials of degree `< s` (triangularity), hence on the
Lagrange polynomials of `S` when `|S| ≤ s`: the rows `(a_{jl})_{1 ≤ l ≤ s}`, `j ∈ S`, are
linearly independent over `ℝ` (`costu_rows_indep`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Polynomial Finset Matrix GelfondSarnak.PisotNumeration

/-- `s!P` is an integral polynomial. -/
theorem costu_factorial_map (P : Polynomial ℚ) (hP : IntegerValued P) :
    ∃ G : Polynomial ℤ, G.map (Int.castRingHom ℚ) = C (P.natDegree.factorial : ℚ) * P := by
  obtain ⟨G, -, hG⟩ := cterm_factorial_poly P hP
  refine ⟨G, eq_of_infinite_eval_eq _ _ ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective
    fun n => ?_
  simp only [Set.mem_ofPred_eq, eval_map, eval_mul, eval_C]
  rw [← hG n, show ((n : ℕ) : ℚ) = (((n : ℕ) : ℤ) : ℚ) by push_cast; rfl, eval₂_at_intCast]
  rfl

/-- `a_{jl} = s! (Δ_l P)(j)` exactly (`rowCoeff` is the floor of an integer). -/
theorem costu_rowCoeff_cast (P : Polynomial ℚ) (hP : IntegerValued P) (j l : ℕ) :
    ((rowCoeff P j l : ℤ) : ℝ) = (P.natDegree.factorial : ℝ) *
      ((hasseDeriv l (P.map (algebraMap ℚ ℝ))).eval (j : ℝ)) := by
  obtain ⟨G, hG⟩ := costu_factorial_map P hP
  have hq : (P.natDegree.factorial : ℚ) * (P.comp (X + C (j : ℚ))).coeff l =
      (((G.comp (X + C (j : ℤ))).coeff l : ℤ) : ℚ) := by
    rw [show (((G.comp (X + C (j : ℤ))).coeff l : ℤ) : ℚ) =
        Int.castRingHom ℚ ((G.comp (X + C (j : ℤ))).coeff l) from rfl,
      ← coeff_map (Int.castRingHom ℚ), map_comp, hG, mul_comp, C_comp, coeff_C_mul]
    simp
  have hr : rowCoeff P j l = (G.comp (X + C (j : ℤ))).coeff l := by
    unfold rowCoeff; rw [hq, Int.floor_intCast]
  have hR : (((P.comp (X + C (j : ℚ))).coeff l : ℚ) : ℝ) =
      (hasseDeriv l (P.map (algebraMap ℚ ℝ))).eval (j : ℝ) := by
    rw [← taylor_coeff, taylor_apply]
    change algebraMap ℚ ℝ _ = _
    rw [← coeff_map, map_comp]
    simp
  rw [hr, ← hR]
  have : (((G.comp (X + C (j : ℤ))).coeff l : ℤ) : ℝ) =
      ((((G.comp (X + C (j : ℤ))).coeff l : ℤ) : ℚ) : ℝ) := by push_cast; rfl
  rw [this, ← hq]
  push_cast
  rfl

variable {ι : Type*} [Fintype ι]

/-- The evaluation functional `ψ(f) = ∑_j v_j f(x_j)`. -/
def costuPsi (x : ι → ℝ) (v : ι → ℝ) (f : Polynomial ℝ) : ℝ := ∑ j, v j * f.eval (x j)

theorem costu_psi_sub (x v : ι → ℝ) (f g : Polynomial ℝ) (c : ℝ) :
    costuPsi x v (f - C c * g) = costuPsi x v f - c * costuPsi x v g := by
  unfold costuPsi
  simp only [eval_sub, eval_mul, eval_C, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Triangularity: if `ψ` vanishes on `Δ_k Q` for `1 ≤ k ≤ s = deg Q`, it vanishes on every
polynomial whose coefficients vanish from index `n ≤ s` on. -/
theorem costu_psi_vanish (x v : ι → ℝ) (Q : Polynomial ℝ) (hQ : Q.leadingCoeff ≠ 0)
    (hψ : ∀ k, 1 ≤ k → k ≤ Q.natDegree → costuPsi x v (hasseDeriv k Q) = 0) :
    ∀ n, n ≤ Q.natDegree → ∀ g : Polynomial ℝ, (∀ N, n ≤ N → g.coeff N = 0) →
      costuPsi x v g = 0 := by
  set s := Q.natDegree with hs
  intro n
  induction n with
  | zero =>
    intro _ g hg
    have : g = 0 := Polynomial.ext fun N => by rw [hg N (Nat.zero_le N), coeff_zero]
    simp [this, costuPsi]
  | succ n ih =>
    intro hn g hg
    set f := hasseDeriv (s - n) Q with hf
    have hfN : ∀ N, n < N → f.coeff N = 0 := by
      intro N hN
      rw [hf, hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hfn : f.coeff n ≠ 0 := by
      rw [hf, hasseDeriv_coeff, show n + (s - n) = s by omega]
      refine mul_ne_zero ?_ hQ
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hg' : ∀ N, n ≤ N → (g - C (g.coeff n / f.coeff n) * f).coeff N = 0 := by
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases hN.lt_or_eq with h | h
      · rw [hg N h, hfN N h, mul_zero, sub_zero]
      · subst h; field_simp; ring
    have h1 := ih (by omega) _ hg'
    rw [costu_psi_sub, hψ (s - n) (by omega) (by omega), mul_zero, sub_zero] at h1
    exact h1

/-- If `ψ` vanishes on all polynomials of degree `< s` and the nodes are distinct with at most
`s` of them, then `v = 0` (Lagrange polynomials). -/
theorem costu_psi_lagrange [DecidableEq ι] (x v : ι → ℝ) (hx : Function.Injective x) (s : ℕ)
    (hcard : Fintype.card ι ≤ s)
    (hψ : ∀ g : Polynomial ℝ, (∀ N, s ≤ N → g.coeff N = 0) → costuPsi x v g = 0) : v = 0 := by
  funext i
  set L : Polynomial ℝ := ∏ j ∈ univ.erase i, (X - C (x j)) with hL
  have hdeg : L.natDegree ≤ Fintype.card ι - 1 := by
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have h := hψ L fun N hN => coeff_eq_zero_of_natDegree_lt (by omega)
  unfold costuPsi at h
  rw [Finset.sum_eq_single i] at h
  · have hne : L.eval (x i) ≠ 0 := by
      rw [hL, eval_prod]
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr fun h' => (ne_of_mem_erase hj) (hx h').symm
    simpa [hne] using h
  · intro j _ hji
    rw [hL, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hji, mem_univ j⟩) (by simp), mul_zero]
  · simp

/-- Paper: c:ostrowski-resonance. For an integer-valued `P` of degree `s ≥ 1` and `|S| ≤ s`,
the integer rows `(a_{j,l+1})_{l < s}`, `j ∈ S`, are linearly independent over `ℝ`. -/
theorem costu_rows_indep (P : Polynomial ℚ) (hP : IntegerValued P) (hs : 1 ≤ P.natDegree)
    (S : Finset ℕ) (hS : S.card ≤ P.natDegree) (v : S → ℝ)
    (hv : ∀ l : Fin P.natDegree, ∑ j : S, v j * (rowCoeff P j ((l : ℕ) + 1) : ℝ) = 0) :
    v = 0 := by
  classical
  set Q := P.map (algebraMap ℚ ℝ) with hQ
  have hQdeg : Q.natDegree = P.natDegree := natDegree_map _
  have hQlc : Q.leadingCoeff ≠ 0 := by
    rw [hQ, leadingCoeff_map]
    have : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hs)
    exact (map_ne_zero (algebraMap ℚ ℝ)).mpr this
  set x : S → ℝ := fun j => ((j : ℕ) : ℝ) with hx
  have hfac : (P.natDegree.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hψ : ∀ k, 1 ≤ k → k ≤ Q.natDegree → costuPsi x v (hasseDeriv k Q) = 0 := by
    intro k hk1 hk2
    have h := hv ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega, costu_rowCoeff_cast P hP] at h
    unfold costuPsi
    have : ∑ j : S, v j * ((P.natDegree.factorial : ℝ) * (hasseDeriv k Q).eval (x j)) =
        (P.natDegree.factorial : ℝ) * ∑ j : S, v j * (hasseDeriv k Q).eval (x j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [← hQ] at h
    rw [this] at h
    exact (mul_eq_zero.mp h).resolve_left hfac
  have hvan := costu_psi_vanish x v Q hQlc hψ _ le_rfl
  rw [hQdeg] at hvan
  refine costu_psi_lagrange x v ?_ P.natDegree (by simpa using hS) hvan
  intro i j hij
  have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := hij
  exact Subtype.ext (by exact_mod_cast this)

end GelfondSarnak.PisotNumeration.COst
