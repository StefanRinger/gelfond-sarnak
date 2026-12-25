import GelfondSarnak.Pisot.TrialHead

/-!
# Trace changes (Appendix E, proof of `d:pisot-integer-change`, (d:integer-trace-change))

"If `δ_k` is the change from the old pair, put `n' = n + ∑_k Tr(β^k δ_k)`. The `δ_k` belong to a
fixed finite subset of `𝒪_∞`, so at large `N` these traces are integers, `|n' − n| = O_m(N^{1/2})`,
and their discrepancy from the physical change `∑_k β^k δ_k` is `O_m(ρ₀^{k_min})`."

* `trPow_eq_int`: for an algebraic integer `δ ∈ ℚ(β)` every `Tr(β^k δ)` is an integer;
* `trPow_sub_le`: there is `ρ₀ < 1` (the largest modulus of a nonreal conjugate of `β`) such that
  `|Tr(β^k δ) − β^k δ| ≤ C_δ ρ₀^k` for every `δ ∈ ℚ(β)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- For an algebraic integer `δ ∈ ℚ(β)` the traces `Tr(β^k δ)` are integers. -/
theorem trPow_eq_int {δ : Fld β} (hδ : IsIntegral ℤ δ) (k : ℕ) : ∃ m : ℤ, trPow β k δ = m := by
  have hx : IsIntegral ℤ (gen β ^ k * δ) := (isIntegral_gen.pow k).mul hδ
  have ht := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := Fld β) hx
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 ht
  refine ⟨m, ?_⟩
  unfold trPow
  rw [← hm]
  simp

open Classical in
/-- The physical discrepancy of the trace: `|Tr(β^k δ) − β^k δ| ≤ C_δ ρ₀^k` with `ρ₀ < 1` the
largest modulus of a nonreal conjugate of `β`. -/
theorem trPow_sub_le (hP : IsPisot β) :
    ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ δ : Fld β, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |trPow β k δ - β ^ k * (δ : ℝ)| ≤ C * ρ₀ ^ k := by
  set E := (Finset.univ : Finset (Emb β)).erase (realEmb β) with hE
  -- the largest modulus of a nonreal conjugate
  obtain ⟨ρ₀, hρ0, hρ1, hρ⟩ : ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ ψ ∈ E, ‖ψ (gen β)‖ ≤ ρ₀ := by
    rcases E.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun ψ hψ => by rw [he] at hψ; exact absurd hψ (Finset.notMem_empty _)⟩
    obtain ⟨ψ₀, hψ₀, hmax⟩ := E.exists_max_image (fun ψ => ‖ψ (gen β)‖) hne
    refine ⟨‖ψ₀ (gen β)‖, norm_nonneg _, ?_, hmax⟩
    exact norm_emb_gen_lt_one hP ψ₀ (Finset.ne_of_mem_erase hψ₀)
  refine ⟨ρ₀, hρ0, hρ1, fun δ => ⟨∑ ψ ∈ E, ‖ψ δ‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun k => ?_⟩⟩
  have htr := trace_eq_real_add (gen β ^ k * δ)
  have hreal : (((gen β ^ k * δ : Fld β) : ℝ)) = β ^ k * (δ : ℝ) := by
    push_cast; rfl
  have hreal' : ((((gen β ^ k * δ : Fld β) : ℝ)) : ℂ) = (β : ℂ) ^ k * (((δ : Fld β) : ℝ) : ℂ) := by
    rw [hreal]; push_cast; ring
  have hsub : ((trPow β k δ - β ^ k * (δ : ℝ) : ℝ) : ℂ) = ∑ ψ ∈ E, ψ (gen β ^ k * δ) := by
    unfold trPow
    push_cast
    rw [htr, hreal', hE]
    ring
  have habs : |trPow β k δ - β ^ k * (δ : ℝ)| = ‖∑ ψ ∈ E, ψ (gen β ^ k * δ)‖ := by
    rw [← hsub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  calc ‖∑ ψ ∈ E, ψ (gen β ^ k * δ)‖ ≤ ∑ ψ ∈ E, ‖ψ (gen β ^ k * δ)‖ := norm_sum_le _ _
    _ ≤ ∑ ψ ∈ E, ρ₀ ^ k * ‖ψ δ‖ := by
        refine Finset.sum_le_sum fun ψ hψ => ?_
        rw [map_mul, map_pow, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hρ ψ hψ) k)
          (norm_nonneg _)
    _ = (∑ ψ ∈ E, ‖ψ δ‖) * ρ₀ ^ k := by rw [← Finset.mul_sum, mul_comm]

end

end GelfondSarnak.Pisot
