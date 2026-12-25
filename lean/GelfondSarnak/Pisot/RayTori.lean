import GelfondSarnak.Pisot.Companion
import GelfondSarnak.Pisot.Fejer

/-!
# Rational classes and the common torus (Appendix C, Lemma `c:ray-tori`, linear sampling)

"One can write `A^{−R}ω/(cD₀) = (a + Uα)/M`, `α = (β, …, β^{d−1})^t`, with integral `a, U`."
In power-basis coordinates the direction of the physical ray at the level `R` and scale `D` is
`physPoint(−1/(Dβ^R)) = ∑_j (β^j/M) V_j` with integer vectors `V_j` (`rayDirection`). Hence the
point of the input `v` is `∑_j (vβ^j/M) V_j`: modulo `ℤ^d` it depends on `v mod M` and on the
parameters `t_j = vβ^j/M mod 1`, `1 ≤ j < d`. Along `v = an + b` on a class `n ≡ n₀ (mod M)` the
parameters move by `aβ^j` per step of the class, and no nonzero integral combination of
`(aβ^j)_{1≤j<d}` is an integer (`ray_nonres`): "every nonzero integral combination of `α` is
irrational".
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

theorem exists_common_den {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ (M : ℕ) (z : ι → ℤ), 0 < M ∧ ∀ i, (q i : ℝ) = z i / M := by
  classical
  set P : ℕ := ∏ j, (q j).den with hPdef
  have hP0 : 0 < P := Finset.prod_pos fun j _ => (q j).den_pos
  refine ⟨P, fun i => (q i).num * ((P / (q i).den : ℕ) : ℤ), hP0, fun i => ?_⟩
  have hdvd : (q i).den ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_nz
  have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hcast : ((P / (q i).den : ℕ) : ℝ) = (P : ℝ) / (q i).den := Nat.cast_div hdvd hden
  rw [Rat.cast_def]
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [hcast]
  field_simp

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem coe_eq_sum_repr (x : Fld β) :
    (x : ℝ) = ∑ j, (((pbasis β).basis.repr x j : ℚ) : ℝ) * β ^ (j : ℕ) := by
  conv_lhs => rw [← (pbasis β).basis.sum_repr x]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pbasis_apply, Rat.smul_def]
  push_cast
  rfl

/-- Lemma `c:ray-tori` (linear sampling): the ray direction at the level `R` and scale `D` is
`∑_j (β^j/M) V_j` with integer vectors `V_j`. -/
theorem rayDirection (D R : ℕ) :
    ∃ (M : ℕ) (V : Fin (dimP β) → Fin (dimP β) → ℤ), 0 < M ∧
      ∀ s : ℝ, physPoint β (-(s / (D * β ^ R))) =
        fun k => ∑ j : Fin (dimP β), s * β ^ (j : ℕ) / M * (V j k : ℝ) := by
  set x : Fin (dimP β) → Fld β := fun k => -(((D : Fld β) * gen β ^ R)⁻¹ * dualB β k) with hx
  obtain ⟨M, z, hM, hz⟩ := exists_common_den
    (fun p : Fin (dimP β) × Fin (dimP β) => (pbasis β).basis.repr (x p.1) p.2)
  refine ⟨M, fun j k => z (k, j), hM, fun s => ?_⟩
  funext k
  have hxk : ((x k : Fld β) : ℝ) = -(((D : ℝ) * β ^ R)⁻¹ * eta β k) := by
    rw [hx]; simp only; push_cast; rfl
  have h1 := coe_eq_sum_repr (x k)
  rw [hxk] at h1
  have e : physPoint β (-(s / (D * β ^ R))) k = s * -(((D : ℝ) * β ^ R)⁻¹ * eta β k) := by
    unfold physPoint; rw [div_eq_mul_inv]; ring
  rw [e, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (((pbasis β).basis.repr (x k) j : ℚ) : ℝ) = (z (k, j) : ℝ) / M from hz (k, j)]
  ring

/-- Splitting off the constant coordinate. -/
theorem sum_fin_dimP_split (f : ℕ → ℝ) :
    ∑ j : Fin (dimP β), f j = f 0 + ∑ i : Fin (dimP β - 1), f ((i : ℕ) + 1) := by
  have hd : 0 < dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range (fun i => f (i + 1))]
  conv_lhs => rw [show dimP β = (dimP β - 1) + 1 by omega]
  rw [Finset.sum_range_succ']
  ring

/-- The index `i + 1` of a nonconstant coordinate. -/
def succI (i : Fin (dimP β - 1)) : Fin (dimP β) := ⟨(i : ℕ) + 1, by have := i.2; omega⟩

/-- No nonzero integral combination of `(aβ^j)_{1≤j<d}` is an integer. -/
theorem ray_nonres {a : ℕ} (ha : 0 < a) (k : Fin (dimP β - 1) → ℤ) (hk : k ≠ 0) :
    ePhase (dotR k (fun i => (a : ℝ) * β ^ ((i : ℕ) + 1))) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := (ePhase_eq_one_iff _).1 h
  set c : Fin (dimP β) → ℤ := fun j => if (j : ℕ) = 0 then -m else
    if hj : (j : ℕ) - 1 < dimP β - 1 then (a : ℤ) * k ⟨(j : ℕ) - 1, hj⟩ else 0 with hc
  have hsum : ∑ j, (c j : ℝ) * β ^ (j : ℕ) = 0 := by
    set F : ℕ → ℝ := fun j => ((if j = 0 then -m else
      if hj : j - 1 < dimP β - 1 then (a : ℤ) * k ⟨j - 1, hj⟩ else 0 : ℤ) : ℝ) * β ^ j with hF
    have e1 : (∑ j : Fin (dimP β), (c j : ℝ) * β ^ (j : ℕ)) = ∑ j : Fin (dimP β), F j := rfl
    rw [e1, sum_fin_dimP_split F]
    have e3 : ∑ i : Fin (dimP β - 1), F ((i : ℕ) + 1) = (m : ℝ) := by
      rw [← hm]
      unfold dotR
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hF]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Fin.is_lt, ↓reduceDIte,
        Fin.eta]
      push_cast
      ring
    rw [e3, hF]
    simp
  have hc0 := int_coords_eq_zero c hsum
  apply hk
  funext i
  have := congrFun hc0 (succI i)
  simp only [hc, succI, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Fin.is_lt,
    ↓reduceDIte, Fin.eta, Pi.zero_apply] at this
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  exact (mul_eq_zero.1 this).resolve_left ha'

end

end GelfondSarnak.Pisot
