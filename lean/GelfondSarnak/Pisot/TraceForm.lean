import GelfondSarnak.Pisot.Field

/-!
# Exact eventual traces from the recurrence (Appendix C)

Paper, proof of Theorem `c:trace-address`, last paragraph: "Condition (c:trace-criterion) is
the recurrence `f` for every reachable scalar length sequence beyond `i₀`. Nonsingularity of
the trace pairing determines `c_a` from the first `d` values there; the recurrence then gives
`|πτ^i(a)| = Tr(c_a β^i)` for all `i ≥ i₀`."

`exists_trace_coeff`: a rational sequence satisfying the recurrence of the minimal polynomial
`f` of `β` beyond `i₀` is `i ↦ Tr(c β^i)` there, for some `c ∈ ℚ(β)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Polynomial Module

noncomputable section

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

/-- The degree `d = [ℚ(β) : ℚ]` is the degree of the minimal polynomial over `ℤ`. -/
theorem finrank_fld : finrank ℚ (Fld β) = (minpoly ℤ β).natDegree := by
  rw [IntermediateField.adjoin.finrank isIntegral_rat,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.out,
    (minpoly.monic hβ.out).natDegree_map]

/-- The powers `β^j`, `j < d`, span `ℚ(β)`. -/
theorem span_pow_gen :
    Submodule.span ℚ (Set.range fun j : Fin (minpoly ℤ β).natDegree => gen β ^ (j : ℕ)) = ⊤ := by
  have hd : (IntermediateField.adjoin.powerBasis (isIntegral_rat (β := β))).dim =
      (minpoly ℤ β).natDegree := by
    rw [← finrank_fld (β := β), PowerBasis.finrank]
  have h := (IntermediateField.adjoin.powerBasis (isIntegral_rat (β := β))).basis.span_eq
  rw [PowerBasis.coe_basis] at h
  rw [← h]
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j, by have := j.2; omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j, by have := j.2; omega⟩, rfl⟩

/-- Nonsingularity of the trace pairing: `Tr(c β^{i₀+j}) = 0` for `j < d` forces `c = 0`. -/
theorem eq_zero_of_trace_pow (hβ0 : β ≠ 0) (i0 : ℕ) (c : Fld β)
    (h : ∀ j < (minpoly ℤ β).natDegree, Algebra.trace ℚ (Fld β) (c * gen β ^ (i0 + j)) = 0) :
    c = 0 := by
  have hall : ∀ y : Fld β, Algebra.trace ℚ (Fld β) (c * gen β ^ i0 * y) = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℚ
        (Set.range fun j : Fin (minpoly ℤ β).natDegree => gen β ^ (j : ℕ)) := by
      rw [span_pow_gen]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [mul_assoc, ← pow_add]
      exact h j j.2
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  have h0 : c * gen β ^ i0 = 0 :=
    (traceForm_nondegenerate (K := ℚ) (L := Fld β)).1 _ fun y => by
      simpa [Algebra.traceForm_apply] using hall y
  have hg : gen β ≠ 0 := by
    intro hg
    apply hβ0
    have := congrArg (fun x : Fld β => (x : ℝ)) hg
    simpa using this
  exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hg)

omit hβ in
/-- The trace sequence `i ↦ Tr(c β^i)` satisfies the recurrence of `f`. -/
theorem trace_recurrence (c : Fld β) (i : ℕ) :
    ∑ k ∈ Finset.range ((minpoly ℤ β).natDegree + 1),
      ((minpoly ℤ β).coeff k : ℚ) * Algebra.trace ℚ (Fld β) (c * gen β ^ (i + k)) = 0 := by
  have h := aeval_gen_minpoly (β := β)
  rw [aeval_eq_sum_range] at h
  have h3 : Algebra.trace ℚ (Fld β) (c * gen β ^ i *
      ∑ k ∈ Finset.range ((minpoly ℤ β).natDegree + 1),
        (minpoly ℤ β).coeff k • gen β ^ k) = 0 := by
    rw [h, mul_zero, map_zero]
  rw [Finset.mul_sum, map_sum] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, map_zsmul, zsmul_eq_mul, mul_assoc, ← pow_add]

/-- Proof of Theorem `c:trace-address`, last paragraph: a rational sequence satisfying the
recurrence of the minimal polynomial of `β` beyond `i₀` has exact traces `Tr(c β^i)` there. -/
theorem exists_trace_coeff (hβ0 : β ≠ 0) (s : ℕ → ℚ) (i0 : ℕ)
    (hrec : ∀ i, i0 ≤ i → ∑ k ∈ Finset.range ((minpoly ℤ β).natDegree + 1),
      ((minpoly ℤ β).coeff k : ℚ) * s (i + k) = 0) :
    ∃ c : Fld β, ∀ i, i0 ≤ i → s i = Algebra.trace ℚ (Fld β) (c * gen β ^ i) := by
  set d := (minpoly ℤ β).natDegree with hd
  let Λ : Fld β →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun c j => Algebra.trace ℚ (Fld β) (c * gen β ^ (i0 + (j : ℕ)))
      map_add' := fun x y => by funext j; simp [add_mul]
      map_smul' := fun a x => by funext j; simp }
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    refine eq_zero_of_trace_pow hβ0 i0 c fun j hj => ?_
    have := congrFun hc ⟨j, hj⟩
    simpa [Λ] using this
  have hsurj : Function.Surjective Λ := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · rw [finrank_fld, Module.finrank_fin_fun]
  obtain ⟨c, hc⟩ := hsurj fun j => s (i0 + j)
  refine ⟨c, ?_⟩
  have hmonic := minpoly.monic hβ.out
  have key : ∀ n, s (i0 + n) = Algebra.trace ℚ (Fld β) (c * gen β ^ (i0 + n)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < d
      · have := congrFun hc ⟨n, hn⟩
        simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at this
        exact this.symm
      · push Not at hn
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
        have h1 := hrec (i0 + r) (by omega)
        have h2 := trace_recurrence c (i0 + r)
        rw [Finset.sum_range_succ] at h1 h2
        rw [← hd] at h2
        have hlead : ((minpoly ℤ β).coeff d : ℚ) = 1 := by
          rw [hd, hmonic.coeff_natDegree]; simp
        rw [hlead, one_mul] at h1 h2
        have hsum : ∑ k ∈ Finset.range d, ((minpoly ℤ β).coeff k : ℚ) * s (i0 + r + k) =
            ∑ k ∈ Finset.range d, ((minpoly ℤ β).coeff k : ℚ) *
              Algebra.trace ℚ (Fld β) (c * gen β ^ (i0 + r + k)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have := ih (r + k) (by omega)
          rw [show i0 + r + k = i0 + (r + k) by ring, this]
        rw [show i0 + (d + r) = i0 + r + d by ring]
        linarith
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact key n

end

end GelfondSarnak.Pisot
