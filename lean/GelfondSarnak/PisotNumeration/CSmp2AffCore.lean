import GelfondSarnak.PisotNumeration.CSmp2AffAlg

/-!
# The affine test, reduction to the row tents

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests for this
same measure": "In the difference at height `b'` the rational part of `ω_c = (A' + Bα)/L_0`
vanishes modulo one, since `N_β^{M_0}A^{−b'}` is integral. The other terms, up to fixed integer
factors, are `w_{b'} D_*^{k−1} α m_i^l y^r u^k z^{l−r−k} t^k` … The term `r = s − 1` is exactly
`w_{b'} v_i t`."

Abstract form: a point `π ∈ ℝ^d` with `E π = V + W α` (`V` integral, `W` an integral `d × r`
matrix; for `π = q_b(1)`, `E = L_0 N_β^{M_0}`, `W = w_b`), the velocity
`v = s a_s m^s y^{s−1} u α`, and the expansion `csmp2_expand`. Then for every coordinate `i`
`‖Δ π_i − (Wv)_i t‖ ≤ ∑_{I ≠ I₀} |n_I| ∑_c |W_{ic}| ‖α_c m^{e+k+1} y^ρ u^{k+1}‖`, where
`I = (l, k, e, ρ)` and `I₀ = (s, 0, s−1, s−1)` is the reserved term.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- The index box of the expansion. -/
def csmp2Ix (s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  range (s + 1) ×ˢ range s ×ˢ range (s + 1) ×ˢ range (s + 1)

/-- The reserved index `(s, 0, s − 1, s − 1)`. -/
def csmp2I0 (s : ℕ) : ℕ × ℕ × ℕ × ℕ := (s, 0, s - 1, s - 1)

theorem csmp2_I0_mem {s : ℕ} (hs : 1 ≤ s) : csmp2I0 s ∈ csmp2Ix s := by
  simp only [csmp2I0, csmp2Ix, mem_product, mem_range]; omega

theorem csmp2_sum_Ix {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ l ∈ range (s + 1), ∑ k ∈ range s, ∑ e ∈ range (s + 1), ∑ ρ ∈ range (s + 1), f l k e ρ =
      ∑ p ∈ csmp2Ix s, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold csmp2Ix
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_product]

/-- The value `α_c m^{e+k+1} y^ρ u^{k+1}` of the bracket of index `p`. -/
def csmp2Br {r : ℕ} (α : Fin r → ℝ) (m y u : ℤ) (p : ℕ × ℕ × ℕ × ℕ) (c : Fin r) : ℝ :=
  α c * ((m : ℝ) ^ (p.2.2.1 + p.2.1 + 1) * (y : ℝ) ^ p.2.2.2 * (u : ℝ) ^ (p.2.1 + 1))

theorem csmp2_circleNorm_int_mul_sum {r : ℕ} (n : ℤ) (w : Fin r → ℤ) (x : Fin r → ℝ) :
    circleNorm ((n : ℝ) * ∑ c, (w c : ℝ) * x c) ≤
      |(n : ℝ)| * ∑ c, |(w c : ℝ)| * circleNorm (x c) := by
  rw [Finset.mul_sum]
  refine (csamp_circleNorm_sum _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h := csamp_circleNorm_intMul (n * w c) (x c)
  rw [Int.cast_mul, abs_mul] at h
  calc circleNorm ((n : ℝ) * ((w c : ℝ) * x c)) = circleNorm (((n : ℝ) * (w c : ℝ)) * x c) := by
        ring_nf
    _ ≤ |(n : ℝ)| * |(w c : ℝ)| * circleNorm (x c) := h
    _ = |(n : ℝ)| * (|(w c : ℝ)| * circleNorm (x c)) := by ring

/-- Paper: c:arithmetic-sampling (the affine test, reduction). -/
theorem csmp2_affine_core {d r : ℕ} (s : ℕ) (hs : 1 ≤ s) (a : ℕ → ℤ) {Bp : ℕ} (hBp : Bp ≠ 0)
    (E : ℕ) (α : Fin r → ℝ) (W : Fin d → Fin r → ℤ) (V : Fin d → ℤ) (π : Fin d → ℝ)
    (hπ : ∀ i, (E : ℝ) * π i = V i + ∑ c, (W i c : ℝ) * α c) (m j y z u t : ℤ) (i : Fin d) :
    circleNorm ((csmp2PolyR s a Bp ((m : ℝ) * ((y : ℝ) + z + ((Bp * E : ℕ) : ℝ) * u * t) + j) -
        csmp2PolyR s a Bp ((m : ℝ) * ((y : ℝ) + z) + j)) * π i -
        (∑ c, (W i c : ℝ) * ((s : ℝ) * a s * (m : ℝ) ^ s * (y : ℝ) ^ (s - 1) * u * α c)) * t) ≤
      ∑ p ∈ (csmp2Ix s).erase (csmp2I0 s),
        |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) := by
  rw [csmp2_expand s a hBp E m j y z u t, csmp2_sum_Ix]
  set f : ℕ × ℕ × ℕ × ℕ → ℝ := fun p =>
    (csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) *
      ((m : ℝ) ^ (p.2.2.1 + p.2.1 + 1) * (y : ℝ) ^ p.2.2.2 * (u : ℝ) ^ (p.2.1 + 1)) with hf
  -- the integral part
  set Z : ℤ := ∑ p ∈ csmp2Ix s, csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 *
      (m ^ (p.2.2.1 + p.2.1 + 1) * y ^ p.2.2.2 * u ^ (p.2.1 + 1)) * V i with hZ
  have hsplit : (E : ℝ) * (∑ p ∈ csmp2Ix s, f p) * π i =
      (∑ p ∈ csmp2Ix s, (csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) *
        ∑ c, (W i c : ℝ) * csmp2Br α m y u p c) + Z := by
    rw [mul_comm (E : ℝ), mul_assoc, hπ i, Finset.sum_mul, hZ]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hf, csmp2Br, Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hsplit]
  have hres : (csmp2Coef a Bp E j z t (csmp2I0 s).1 (csmp2I0 s).2.1 (csmp2I0 s).2.2.1
      (csmp2I0 s).2.2.2 : ℝ) * ∑ c, (W i c : ℝ) * csmp2Br α m y u (csmp2I0 s) c =
      (∑ c, (W i c : ℝ) * ((s : ℝ) * a s * (m : ℝ) ^ s * (y : ℝ) ^ (s - 1) * u * α c)) * t := by
    simp only [csmp2Coef, csmp2I0, csmp2Br]
    have h1 : s - 1 + 0 + 1 = s := by omega
    have h2 : s - (0 + 1) - (s - 1) = 0 := by omega
    rw [h1, h2]
    simp only [Nat.choose_one_right, Nat.choose_self, Nat.sub_self, zero_add, pow_zero,
      pow_one, mul_one, one_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [← Finset.add_sum_erase _ _ (csmp2_I0_mem hs), hres]
  rw [show ∀ A B C : ℝ, B + A + C - B = A + C from fun A B C => by ring]
  rw [circleNorm_add_int]
  refine (csamp_circleNorm_sum _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact csmp2_circleNorm_int_mul_sum _ (W i) _

end GelfondSarnak.PisotNumeration
