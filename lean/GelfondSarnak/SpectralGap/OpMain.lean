import GelfondSarnak.SpectralGap.OpSpec

/-!
# No constant output for a near-diagonal hyperbolic operator

Paper: e:operator. Let `L` satisfy the cone estimates of `OpConeData`, let `O` be a bounded
output map and `φ` a square-summable input family. Then `∑ⱼ ‖O (L ^ n φⱼ)‖²` cannot equal one
fixed positive constant for every `n ≥ 1`.

Proof. The vectors `B` with bounded output orbit form a subspace containing `N`. Its part
`V = B ⊓ Nᗮ` is finite-dimensional and invariant under `F = π ∘ L`, which is injective there;
its inverse `G` has all eigenvalues of modulus `< 1`, so `G ^ n → 0`. Writing
`x = L ^ n (G ^ n x) + ν` with `ν ∈ N`, every `x ∈ V` has output tending to zero, uniformly
on bounded sets of `V` by a basis bound. The `N`-parts of the inputs decay uniformly. Hence
the total output tends to zero.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology Module

namespace OpConeData

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : OpConeData E) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (O : E →L[ℂ] F)

/-- The vectors with bounded output orbit. -/
def OpB : Submodule ℂ E where
  carrier := {g | ∃ M : ℝ, ∀ n : ℕ, ‖O ((D.L ^ n) g)‖ ≤ M}
  zero_mem' := ⟨0, fun n => by simp⟩
  add_mem' := by
    rintro a b ⟨M1, h1⟩ ⟨M2, h2⟩
    exact ⟨M1 + M2, fun n => by
      rw [map_add, map_add]
      exact (norm_add_le _ _).trans (add_le_add (h1 n) (h2 n))⟩
  smul_mem' := by
    rintro c a ⟨M, h⟩
    exact ⟨‖c‖ * M, fun n => by
      rw [map_smul, map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)⟩

omit [CompleteSpace E] in
theorem Op_norm_O_N_le {ν : E} (hν : ν ∈ D.N) (n : ℕ) :
    ‖O ((D.L ^ n) ν)‖ ≤ ‖O‖ * (D.C * D.β ^ n * ‖ν‖) :=
  (O.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.decay_of_mem_N hν n) (norm_nonneg _))

omit [CompleteSpace E] in
theorem Op_N_le_B : D.N ≤ D.OpB O := by
  intro ν hν
  refine ⟨‖O‖ * (D.C * ‖ν‖), fun n => (D.Op_norm_O_N_le O hν n).trans ?_⟩
  have h1 : D.β ^ n ≤ 1 := pow_le_one₀ D.β_pos.le D.β_lt_one.le
  have h2 := D.C_pos
  have h3 : D.C * D.β ^ n * ‖ν‖ ≤ D.C * ‖ν‖ := by
    have := norm_nonneg ν
    nlinarith [mul_nonneg (mul_nonneg h2.le this) (sub_nonneg.2 h1)]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

omit [CompleteSpace E] in
theorem Op_L_mem_B {g : E} (hg : g ∈ D.OpB O) : D.L g ∈ D.OpB O := by
  obtain ⟨M, h⟩ := hg
  exact ⟨M, fun n => by
    have := h (n + 1)
    rwa [pow_succ, ContinuousLinearMap.mul_apply] at this⟩

theorem Op_π_mem_B {g : E} (hg : g ∈ D.OpB O) : D.Opπ g ∈ D.OpB O := by
  have := (D.OpB O).sub_mem hg (D.Op_N_le_B O (D.Op_sub_π_mem g))
  rwa [sub_sub_cancel] at this

/-- The finite-dimensional space of bounded-output vectors in `Nᗮ`. -/
def OpV : Submodule ℂ E := D.OpB O ⊓ D.Nᗮ

instance Op_finiteDimensional_V : FiniteDimensional ℂ (D.OpV O) := by
  have := D.Op_finiteDimensional_orth
  exact Submodule.finiteDimensional_of_le inf_le_right

theorem OpF_mem_V {x : E} (hx : x ∈ D.OpV O) : D.OpF x ∈ D.OpV O :=
  ⟨D.Op_π_mem_B O (D.Op_L_mem_B O hx.1), D.OpF_mem_orth x⟩

/-- `F = π ∘ L` restricted to `V`. -/
def OpFV : Module.End ℂ (D.OpV O) :=
  (D.OpF : E →ₗ[ℂ] E).restrict fun _ hx => D.OpF_mem_V O hx

theorem OpFV_apply (y : D.OpV O) : ((D.OpFV O y : D.OpV O) : E) = D.OpF y := rfl

theorem OpFV_pow_apply (n : ℕ) (y : D.OpV O) :
    (((D.OpFV O ^ n) y : D.OpV O) : E) = (D.OpF ^ n) y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, OpFV_apply, pow_succ,
        ContinuousLinearMap.mul_apply]

theorem OpFV_injective : Function.Injective (D.OpFV O) :=
  (injective_iff_map_eq_zero _).2 fun y hy =>
    Subtype.ext (D.OpF_injOn y.2.2 (congrArg Subtype.val hy))

/-- The inverse of `F` on `V`. -/
def OpGV : Module.End ℂ (D.OpV O) :=
  (LinearEquiv.ofInjectiveEndo _ (D.OpFV_injective O)).symm.toLinearMap

theorem OpFV_GV (y : D.OpV O) : D.OpFV O (D.OpGV O y) = y :=
  (LinearEquiv.ofInjectiveEndo _ (D.OpFV_injective O)).apply_symm_apply y

theorem OpFV_pow_GV_pow (n : ℕ) (y : D.OpV O) : (D.OpFV O ^ n) ((D.OpGV O ^ n) y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, pow_succ', Module.End.mul_apply, Module.End.mul_apply, OpFV_GV, ih]

/-- Paper: e:operator. The eigenvalues of the inverse `G` have modulus `< 1`. -/
theorem OpGV_eig (μ : ℂ) (hμ : (D.OpGV O).HasEigenvalue μ) : ‖μ‖ < 1 := by
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  have hGy : D.OpGV O y = μ • y := Module.End.mem_eigenspace_iff.1 hy.1
  have hy0 : y ≠ 0 := hy.2
  have h1 := D.OpFV_GV O y
  rw [hGy, map_smul] at h1
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact hy0 h1.symm
  have h2 : D.OpFV O y = μ⁻¹ • y := by
    calc D.OpFV O y = μ⁻¹ • (μ • D.OpFV O y) := (inv_smul_smul₀ hμ0 _).symm
      _ = μ⁻¹ • y := by rw [h1]
  have h3 : D.Opπ (D.L y) = μ⁻¹ • (y : E) := congrArg Subtype.val h2
  by_contra hlt
  push Not at hlt
  have hinv : ‖μ⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hlt
  have heq : D.L y = μ⁻¹ • (y : E) + (D.L y - D.Opπ (D.L y)) := by
    rw [h3]
    abel
  have hN := D.Op_mem_N_of_eigen (D.Op_sub_π_mem (D.L y)) heq hinv
  have h4 := D.N.inf_orthogonal_eq_bot
  rw [eq_bot_iff] at h4
  exact hy0 (Subtype.ext ((Submodule.mem_bot ℂ).1 (h4 ⟨hN, y.2.2⟩)))

/-- A uniform output bound on `V`. -/
theorem Op_K_bound : ∃ K : ℝ, ∀ y ∈ D.OpV O, ∀ k : ℕ, ‖O ((D.L ^ k) y)‖ ≤ K * ‖y‖ := by
  obtain ⟨m, b, K, hb, hK, hbd⟩ := Op_basis_bound (F := F) (D.OpV O)
  have hM : ∀ i, ∃ M : ℝ, ∀ n : ℕ, ‖O ((D.L ^ n) (b i))‖ ≤ M := fun i => (hb i).1
  choose M hM using hM
  refine ⟨K * ∑ i, M i, fun y hy k => ?_⟩
  have := hbd (O ∘L D.L ^ k) y hy
  simp only [ContinuousLinearMap.comp_apply] at this
  have hKy : 0 ≤ K * ‖y‖ := mul_nonneg hK (norm_nonneg _)
  calc ‖O ((D.L ^ k) y)‖ ≤ K * ‖y‖ * ∑ i, ‖O ((D.L ^ k) (b i))‖ := this
    _ ≤ K * ‖y‖ * ∑ i, M i := by
        gcongr with i
        exact hM i k
    _ = (K * ∑ i, M i) * ‖y‖ := by ring

/-- Paper: e:operator. Every vector of `V` has output tending to zero. -/
theorem Op_tendsto_of_mem_V {x : E} (hx : x ∈ D.OpV O) :
    Tendsto (fun m : ℕ => ‖O ((D.L ^ m) x)‖) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := D.Op_K_bound O
  have hG := Op_tendsto_pow_apply_zero (D.OpGV O) (D.OpGV_eig O) ⟨x, hx⟩
  have hG' : Tendsto (fun n : ℕ => K * ‖(((D.OpGV O ^ n) ⟨x, hx⟩ : D.OpV O) : E)‖) atTop
      (𝓝 0) := by
    simpa using hG.norm.const_mul K
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (hG'.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨y, hydef⟩ : ∃ y, y = (D.OpGV O ^ n) ⟨x, hx⟩ := ⟨_, rfl⟩
  rw [← hydef] at hn
  have hy : D.Opπ ((D.L ^ n) y) = x := by
    rw [D.Opπ_L_pow, D.Opπ_of_mem_orth y.2.2, ← D.OpFV_pow_apply, hydef, D.OpFV_pow_GV_pow]
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = (D.L ^ n) (y : E) - x := ⟨_, rfl⟩
  have hν : ν ∈ D.N := D.Op_mem_N_of_π_eq_zero (by rw [hνdef, map_sub, hy, D.Opπ_of_mem_orth hx.2, sub_self])
  have hlim : Tendsto (fun m : ℕ => ‖O‖ * (D.C * D.β ^ m * ‖ν‖)) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one D.β_pos.le D.β_lt_one).const_mul
      D.C).mul_const ‖ν‖).const_mul ‖O‖
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨m0, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hxν : x = (D.L ^ n) (y : E) - ν := by rw [hνdef, sub_sub_cancel]
  have hx' : (D.L ^ m) x = (D.L ^ (m + n)) (y : E) - (D.L ^ m) ν := by
    rw [hxν, map_sub, pow_add, ContinuousLinearMap.mul_apply]
  rw [hx', map_sub]
  calc ‖O ((D.L ^ (m + n)) (y : E)) - O ((D.L ^ m) ν)‖
      ≤ ‖O ((D.L ^ (m + n)) (y : E))‖ + ‖O ((D.L ^ m) ν)‖ := norm_sub_le _ _
    _ ≤ K * ‖(y : E)‖ + ‖O‖ * (D.C * D.β ^ m * ‖ν‖) :=
        add_le_add (hK y y.2 _) (D.Op_norm_O_N_le O hν m)
    _ < ε / 2 + ε / 2 := add_lt_add hn (hm0 m hm)
    _ = ε := by ring

end Main

end OpConeData

/-- Paper: e:operator. The total output `∑ⱼ ‖O (L ^ n φⱼ)‖²` of a square-summable input
family cannot be one fixed positive constant for every `n ≥ 1`. -/
theorem OpConeData.no_constant_output {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : OpConeData E) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (O : E →L[ℂ] F)
    {J : Type*} (φ : J → E) (hφ : Summable fun j => ‖φ j‖ ^ 2) (c : ℝ) (hc : 0 < c)
    (hf : ∀ n : ℕ, 1 ≤ n → HasSum (fun j => ‖O ((D.L ^ n) (φ j))‖ ^ 2) c) : False := by
  have hB : ∀ j, φ j ∈ D.OpB O := by
    intro j
    refine ⟨Real.sqrt c + ‖O‖ * ‖φ j‖, fun n => ?_⟩
    have hs := Real.sqrt_nonneg c
    have hO := mul_nonneg (norm_nonneg O) (norm_nonneg (φ j))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := O.le_opNorm (φ j)
      simp only [pow_zero, ContinuousLinearMap.one_apply]
      linarith
    · have h1 : ‖O ((D.L ^ n) (φ j))‖ ^ 2 ≤ c :=
        le_hasSum (hf n hn) j (fun i _ => by positivity)
      have h2 := Real.abs_le_sqrt h1
      rw [abs_of_nonneg (norm_nonneg _)] at h2
      linarith
  have hπV : ∀ j, D.Opπ (φ j) ∈ D.OpV O := fun j => ⟨D.Op_π_mem_B O (hB j), D.Opπ_mem _⟩
  obtain ⟨k, b, K, hb, hK, hbd⟩ := Op_basis_bound (F := F) (D.OpV O)
  set s : ℕ → ℝ := fun n => ∑ i, ‖O ((D.L ^ n) (b i))‖ with hsdef
  have hs : Tendsto s atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin k))
      (fun i _ => D.Op_tendsto_of_mem_V O (hb i))
    simpa [hsdef] using this
  set a : ℕ → ℝ := fun n => K * s n * 2 + ‖O‖ * (D.C * D.β ^ n) with hadef
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := (hs.const_mul K).mul_const 2
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one D.β_pos.le D.β_lt_one).const_mul
      D.C).const_mul ‖O‖
    simpa [hadef] using h1.add h2
  have hbound : ∀ n j, ‖O ((D.L ^ n) (φ j))‖ ≤ a n * ‖φ j‖ := by
    intro n j
    have hsplit : φ j = D.Opπ (φ j) + (φ j - D.Opπ (φ j)) := by abel
    have e1 := hbd (O ∘L D.L ^ n) _ (hπV j)
    simp only [ContinuousLinearMap.comp_apply] at e1
    have e2 := D.Op_norm_O_N_le O (D.Op_sub_π_mem (φ j)) n
    have e3 := D.Op_norm_π_le (φ j)
    have e4 := D.Op_norm_sub_π_le (φ j)
    have hs0 : 0 ≤ s n := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hCβ : 0 ≤ D.C * D.β ^ n := mul_nonneg D.C_pos.le (pow_nonneg D.β_pos.le n)
    calc ‖O ((D.L ^ n) (φ j))‖
        = ‖O ((D.L ^ n) (D.Opπ (φ j))) + O ((D.L ^ n) (φ j - D.Opπ (φ j)))‖ := by
          rw [← map_add, ← map_add, ← hsplit]
      _ ≤ ‖O ((D.L ^ n) (D.Opπ (φ j)))‖ + ‖O ((D.L ^ n) (φ j - D.Opπ (φ j)))‖ :=
          norm_add_le _ _
      _ ≤ K * ‖D.Opπ (φ j)‖ * s n + ‖O‖ * (D.C * D.β ^ n * ‖φ j - D.Opπ (φ j)‖) :=
          add_le_add e1 e2
      _ ≤ K * (2 * ‖φ j‖) * s n + ‖O‖ * (D.C * D.β ^ n * ‖φ j‖) := by gcongr
      _ = a n * ‖φ j‖ := by rw [hadef]; ring
  have hle : ∀ n, 1 ≤ n → c ≤ a n ^ 2 * ∑' j, ‖φ j‖ ^ 2 := by
    intro n hn
    refine hasSum_le (fun j => ?_) (hf n hn) (hφ.hasSum.mul_left (a n ^ 2))
    have h0 := norm_nonneg (O ((D.L ^ n) (φ j)))
    calc ‖O ((D.L ^ n) (φ j))‖ ^ 2 ≤ (a n * ‖φ j‖) ^ 2 := pow_le_pow_left₀ h0 (hbound n j) 2
      _ = a n ^ 2 * ‖φ j‖ ^ 2 := by ring
  have hlim : Tendsto (fun n => a n ^ 2 * ∑' j, ‖φ j‖ ^ 2) atTop (𝓝 0) := by
    simpa using (ha.pow 2).mul_const (∑' j, ‖φ j‖ ^ 2)
  have : c ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle⟩)
  linarith

end GelfondSarnak.Spectral
