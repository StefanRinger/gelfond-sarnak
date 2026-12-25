import GelfondSarnak.Morphic.TwistBranches
import GelfondSarnak.Morphic.RationalPairingProof

/-!
# Lemma d:height-projection, case `τ = 0`: from short averages to the rational projection

Paper, proof of Lemma d:height-projection: "The second assertion of Lemma d:short-projected says
that the distance of the unprojected mean `L_{H,0}(bA)` to `𝓗₀` tends to zero. The same holds for
`b(n) = e(−an/q)` by its finite multiplicative decomposition, at each fixed `q`. The mean
ergodic theorem therefore puts the invariant projection of `e(−an/q)A` in `𝓗₀`. Multiplication by
`e(an/q)` maps the invariant space unitarily onto the `e(a/q)` eigenspace. Hence every rational
eigenprojection of `A` belongs to `𝓗`, and so does their orthogonal sum. […] If `τ = 0`, `Z` is
invariant and `𝓡(ZA) = Z𝓡A`."

Here the argument is run in the extension directly for the weight coordinate `B = ZA`:

* `inner_twistedAvg_eigen`: an eigenvector `e` with eigenvalue `c` sees the twisted Cesàro means
  `H⁻¹∑_{h<H} c̄^h U^h v` exactly as it sees `v` (this replaces the mean ergodic theorem);
* `rationalProjection_mem_closure_span`: if a set `S` of rational eigenvectors is such that every
  rational eigenvector orthogonal to `S` is orthogonal to `v`, then `𝓡v` lies in the closed span
  of `S` (the projection onto the complement commutes with `U`);
* `twistZero_of`: with the generators `Zφ(x)r_q^a`, the case `τ = 0` follows from
  `ExtensionShortHeight`, the short-average statement in the extension: the twisted means of
  `B` are close to the span of the generators.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-! ### Eigenvectors and twisted means -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem inner_map_eigen (U : H →ₗᵢ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) {e : H} (he : U e = c • e)
    (w : H) : ⟪e, U w⟫_ℂ = c * ⟪e, w⟫_ℂ := by
  have h := LinearIsometry.inner_map_map U e w
  rw [he, inner_smul_left] at h
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  calc ⟪e, U w⟫_ℂ = (c * conj c) * ⟪e, U w⟫_ℂ := by rw [hcc, one_mul]
    _ = c * (conj c * ⟪e, U w⟫_ℂ) := by ring
    _ = c * ⟪e, w⟫_ℂ := by rw [h]

theorem inner_iterate_eigen (U : H →ₗᵢ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) {e : H}
    (he : U e = c • e) (w : H) (n : ℕ) : ⟪e, (⇑U)^[n] w⟫_ℂ = c ^ n * ⟪e, w⟫_ℂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', inner_map_eigen U hc he, ih, pow_succ]
    ring

/-- The twisted Cesàro mean `H⁻¹ ∑_{h<H} c̄^h U^h v`. -/
def twistedAvg (U : H →ₗᵢ[ℂ] H) (c : ℂ) (n : ℕ) (v : H) : H :=
  ((n : ℂ))⁻¹ • ∑ h ∈ Finset.range n, (conj c) ^ h • (⇑U)^[h] v

/-- An eigenvector sees the twisted means of `v` as it sees `v`. -/
theorem inner_twistedAvg_eigen (U : H →ₗᵢ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) {e : H}
    (he : U e = c • e) {n : ℕ} (hn : 1 ≤ n) (v : H) :
    ⟪e, twistedAvg U c n v⟫_ℂ = ⟪e, v⟫_ℂ := by
  have hcc : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  have hterm : ∀ h ∈ Finset.range n, ⟪e, (conj c) ^ h • (⇑U)^[h] v⟫_ℂ = ⟪e, v⟫_ℂ := by
    intro h _
    rw [inner_smul_right, inner_iterate_eigen U hc he, ← mul_assoc, ← mul_pow, hcc, one_pow,
      one_mul]
  rw [twistedAvg, inner_smul_right, inner_sum, Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega)), one_mul]

variable [CompleteSpace H]

/-- If every rational eigenvector orthogonal to a set `S` of rational eigenvectors is orthogonal
to `v`, the rational projection of `v` lies in the closed span of `S`. -/
theorem rationalProjection_mem_closure_span (U : H →ₗᵢ[ℂ] H) {S : Set H}
    (hS : S ⊆ rationalEigenvectors U) (v : H)
    (hv : ∀ e ∈ rationalEigenvectors U, (∀ s ∈ S, ⟪s, e⟫_ℂ = 0) → ⟪e, v⟫_ℂ = 0) :
    rationalProjection U v ∈ (Submodule.span ℂ S).topologicalClosure := by
  set K := (Submodule.span ℂ S).topologicalClosure with hK
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hSK : ∀ s ∈ S, s ∈ K := fun s hs =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hs)
  -- `U` preserves `Kᗮ`
  have hUKo : ∀ x ∈ Kᗮ, U x ∈ Kᗮ := by
    intro x hx
    have hle : Submodule.span ℂ S ≤ (ℂ ∙ U x)ᗮ := by
      rw [Submodule.span_le]
      intro s hs
      obtain ⟨α, hα, hUs⟩ := hS hs
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      have h := LinearIsometry.inner_map_map U s x
      rw [hUs, inner_smul_left] at h
      have hsx : ⟪s, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (hSK s hs) hx
      rw [hsx] at h
      have hc : conj (fourier (1 : ℤ) α) ≠ 0 := by
        rw [map_ne_zero]
        intro h0
        have := norm_fourier_one α
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      exact (mul_eq_zero.mp h).resolve_left hc
    have hK' : K ≤ (ℂ ∙ U x)ᗮ :=
      Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    rw [Submodule.mem_orthogonal]
    intro k hk
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hK' hk)
  -- `U` preserves `K`
  have hUK : ∀ k ∈ K, U k ∈ K := by
    have hle : Submodule.span ℂ S ≤ K.comap (U : H →ₗ[ℂ] H) := by
      rw [Submodule.span_le]
      intro s hs
      obtain ⟨α, hα, hUs⟩ := hS hs
      show U s ∈ K
      rw [hUs]
      exact K.smul_mem _ (hSK s hs)
    have hcl : IsClosed ((K.comap (U : H →ₗ[ℂ] H) : Set H)) :=
      (Submodule.isClosed_topologicalClosure _).preimage U.continuous
    intro k hk
    exact Submodule.topologicalClosure_minimal _ hle hcl hk
  -- the projection onto `Kᗮ` commutes with `U`
  set Q : H →L[ℂ] H := Kᗮ.starProjection with hQ
  have hQU : ∀ x, Q (U x) = U (Q x) := by
    intro x
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hUKo _ (Submodule.starProjection_apply_mem _ _)) ?_
    intro w hw
    have hdec : x - Q x ∈ K := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) x
      rwa [Submodule.orthogonal_orthogonal] at this
    rw [← map_sub]
    exact Submodule.inner_right_of_mem_orthogonal (hUK _ hdec) hw
  have hQe : ∀ e ∈ rationalEigenvectors U, Q e ∈ rationalEigenvectors U := by
    rintro e ⟨α, hα, he⟩
    exact ⟨α, hα, by rw [← hQU, he, map_smul]⟩
  have hQadj : ContinuousLinearMap.adjoint Q = Q :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := Q)).mp (isSelfAdjoint_starProjection _)
  have hcomm := rationalProjection_comm_of U U Q
    (fun e he => Submodule.le_topologicalClosure _ (Submodule.subset_span (hQe e he)))
    (fun e he => by
      rw [hQadj]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hQe e he))) v
  have hQv : rationalProjection U (Q v) = 0 := by
    rw [rationalProjection, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro w hw
    refine inner_eq_zero_of_mem_closure_span hw fun e he => ?_
    rw [hQ, ← Submodule.inner_starProjection_left_eq_right]
    refine hv _ (hQe e he) fun s hs => ?_
    exact Submodule.inner_right_of_mem_orthogonal (hSK s hs)
      (Submodule.starProjection_apply_mem _ _)
  have h0 : Q (rationalProjection U v) = 0 := by rw [hcomm, hQv]
  rw [hQ, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
  exact h0

end Hilbert

/-! ### Rational eigenvalues as powers of roots of unity -/

theorem exists_rootQ_pow_of_rationalPoint {α : Circle1} (hα : α ∈ rationalPoints) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ k : ℕ, fourier (1 : ℤ) α = rootQ m ^ k := by
  obtain ⟨r, rfl⟩ := hα
  have hden : (0 : ℤ) < r.den := by exact_mod_cast r.pos
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = r.num / r.den := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = r.num % r.den :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hden.ne')⟩
  have h1 : r.num = r.den * z + (k : ℤ) := by
    have := Int.mul_ediv_add_emod r.num (r.den : ℤ)
    rw [hk, hz]; linarith
  have hr : (r : ℝ) = (z : ℝ) + (k : ℝ) / r.den := by
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [Rat.cast_def, show (r.num : ℝ) = ((r.den * z + k : ℤ) : ℝ) by exact_mod_cast h1]
    push_cast
    field_simp
  refine ⟨r.den, r.pos, k, ?_⟩
  rw [← fourier_one_div_eq_rootQ_pow, fourier_coe_apply, fourier_coe_apply, hr]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 * ((z : ℂ) + (k : ℂ) / (r.den : ℂ)) / 1 =
      (z : ℂ) * (2 * Real.pi * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I * 1 *
        ((k : ℂ) / (r.den : ℂ)) / 1 by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    one_mul]

/-! ### The statements and the case `τ = 0` -/

/-- Statement, proved (`extensionShortHeight_of` in `ExtensionShortSplit.lean`). Paper, proof of
Lemma d:height-projection, case `τ = 0`: "The second assertion of Lemma d:short-projected says that
the distance of the unprojected mean `L_{H,0}(bA)` to `𝓗₀` tends to zero. The same holds for
`b(n) = e(−an/q)` by its finite multiplicative decomposition, at each fixed `q`", with the twist
restored (`B = ZA`, `Z` invariant since `τ = 0`) and the prime-power reduction, in every
step-invariant extension: the twisted means `H⁻¹∑_{h<H} e(−kh/m) S^h B` of the weight coordinate
come arbitrarily close in `L²(ξ')` to the span of the generators `Zφ(x)r_q^a`. -/
def ExtensionShortHeight : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ g : ℕ → ℂ, BoundedSeq g →
    CoprimeMultiplicative g → g 1 = 1 →
    ∀ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure), d.Standing →
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) →
      (∀ j n, d.weight j n = conj (g n)) →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hB : MemLp coord0 2 (ξ.map Prod.snd)) (σ : ℕ → ℕ) (t : ℕ → ℝ),
      IsTwistData d g σ t 0 →
      ∀ (ψ : ℕ → ℕ) (ξ' : Measure (P.JointPoint × HRZ)), StrictMono ψ →
        IsHRZLimit d (σ ∘ ψ) (t ∘ ψ) ξ' → ∀ hstep : MeasurePreserving (hrzStep P D) ξ' ξ',
        ∀ hπ : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.2) ξ' (ξ.map Prod.snd),
        ∀ m : ℕ, 1 ≤ m → ∀ (k : ℕ) (ε : ℝ), 0 < ε →
          ∃ n : ℕ, 1 ≤ n ∧ ∃ s ∈ Submodule.span ℂ (hrzGenSet ξ'),
            ‖twistedAvg (koopman hstep) (rootQ m ^ k) n
                (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)) - s‖ ≤ ε

/-- Paper, Lemma d:height-projection, case `τ = 0`, from the short-average statement in the
extension: the rational projection commutes with the pullback, the generators are rational
eigenvectors, and every rational eigenvector orthogonal to them is orthogonal to `B`. -/
theorem twistZero_of (h : ExtensionShortHeight) : TwistZero := by
  intro P D hD g hgb hmult hg1 d base hst hpt hwt ξ hξ hS hB σ t hdata ψ ξ' hψ hlim hstep hπ
  have := hlim.1
  have hJ : ∀ v, (Lp.compMeasurePreservingₗᵢ ℂ _ hπ).toContinuousLinearMap
      ((⇑(koopman hS))^[1] v) =
        koopman hstep ((Lp.compMeasurePreservingₗᵢ ℂ _ hπ).toContinuousLinearMap v) := by
    intro v
    rw [Function.iterate_one]
    exact compMeasurePreserving_koopman hπ hS hstep (fun z => rfl) v
  have hint : Lp.compMeasurePreservingₗᵢ ℂ _ hπ
      (rationalProjection (koopman hS) (hB.toLp coord0)) =
        rationalProjection (koopman hstep) (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)) :=
    rationalProjection_intertwine (koopman hS) (koopman hstep)
      (Lp.compMeasurePreservingₗᵢ ℂ _ hπ).toContinuousLinearMap le_rfl hJ (hB.toLp coord0)
  rw [hint]
  refine rationalProjection_mem_closure_span (koopman hstep) ?_ _ ?_
  · rintro s ⟨φ, q, a, hφ, hm, rfl⟩
    obtain ⟨α, hα, he⟩ := exists_rationalPoint_rootQ_pow (q + 1) a
    exact ⟨α, hα, by rw [koopman_hrzGen, he]⟩
  · rintro e ⟨α, hα, he⟩ horth
    obtain ⟨m, hm, k, hk⟩ := exists_rootQ_pow_of_rationalPoint hα
    rw [hk] at he
    have hc : ‖rootQ m ^ k‖ = 1 := by rw [norm_pow, norm_rootQ, one_pow]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn, s, hs, hdist⟩ := h P D hD g hgb hmult hg1 d base hst hpt hwt ξ hξ hB σ t
      hdata ψ ξ' hψ hlim hstep hπ m hm k (ε / (‖e‖ + 1)) (by positivity)
    rw [← inner_twistedAvg_eigen (koopman hstep) hc he hn]
    have hes : ⟪e, s⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (inner_eq_zero_of_mem_closure_span
        (Submodule.le_topologicalClosure _ hs) horth)
    have he0 : 0 ≤ ‖e‖ := norm_nonneg _
    calc ‖⟪e, twistedAvg (koopman hstep) (rootQ m ^ k) n
          (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0))⟫_ℂ‖
        = ‖⟪e, twistedAvg (koopman hstep) (rootQ m ^ k) n
            (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)) - s⟫_ℂ‖ := by
          rw [inner_sub_right, hes, sub_zero]
      _ ≤ ‖e‖ * ‖twistedAvg (koopman hstep) (rootQ m ^ k) n
            (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)) - s‖ := norm_inner_le_norm _ _
      _ ≤ ‖e‖ * (ε / (‖e‖ + 1)) := mul_le_mul_of_nonneg_left hdist he0
      _ ≤ 0 + ε := by
          rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

end

end GelfondSarnak.Morphic
