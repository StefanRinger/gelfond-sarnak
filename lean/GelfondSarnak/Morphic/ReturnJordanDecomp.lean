import GelfondSarnak.Morphic.ReturnJordanSpace
import GelfondSarnak.Morphic.JordanVanishing

/-!
# The Jordan expansion of `VL_m` on `𝓡_ℂ` and the roots of the return-length recurrence

Paper, subsection d:returns: "On `𝓡*` consider `Uφ(V) = φ(VM)` and the cyclic space generated
by `u|_𝓡`. Its minimal polynomial, the return-length recurrence, is rational …"

* `decomp`, `coef`: `u|_𝓡 = Σ_α u_α` with `u_α` in the generalized eigenspace of `α`, and
  `coef α j = (U − α)^j u_α`;
* `seqC_expand`: `VL_m = Σ_α Σ_{j ≤ K} C(m,j) α^{m−j} (coef α j)(V)` on `𝓡_ℂ`;
* `retU_coef`: `U(coef α j) = α coef α j + coef α (j+1)`;
* `returnRec_dvd_annP`: the return-length recurrence divides `Π_α (X − α)^K` (the complex
  annihilator of `u|_𝓡`), by reduction to rational coefficients with `ℚ`-linear functionals
  on `ℂ` and the minimality of `returnRec`;
* `mem_support_of_returnRoots`: every root of the recurrence carries a nonzero
  component `u_α`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset Polynomial

namespace GelfondSarnak.Morphic

noncomputable section

/-- `(g(T*)φ)(x) = Σ_i g_i φ(T^i x)`. -/
theorem aeval_dual_apply {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E) (g : ℂ[X])
    (φ : Module.Dual ℂ E) (x : E) :
    aeval T.dualMap g φ x = ∑ i ∈ range (g.natDegree + 1), g.coeff i * φ ((T ^ i) x) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, dualMap_pow_apply, smul_eq_mul]

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- `U = T*` on `𝓡_ℂ*`. -/
abbrev retU (a₀ : D.Letter) : Module.End ℂ (Module.Dual ℂ (D.returnSpaceC a₀)) :=
  (D.retT a₀).dualMap

/-- The dimension bound `K = dim 𝓡_ℂ*` for the nilpotency index. -/
abbrev jdim (a₀ : D.Letter) : ℕ := Module.finrank ℂ (Module.Dual ℂ (D.returnSpaceC a₀))

/-- `u|_𝓡 = Σ_α u_α`, `u_α` in the generalized eigenspace of `α`. -/
def decomp (a₀ : D.Letter) : ℂ →₀ Module.Dual ℂ (D.returnSpaceC a₀) :=
  Classical.choose (exists_genEigen_decomp (D.retU a₀) (D.lenL a₀))

theorem decomp_mem (a₀ : D.Letter) (α : ℂ) :
    D.decomp a₀ α ∈ (D.retU a₀).maxGenEigenspace α :=
  (Classical.choose_spec (exists_genEigen_decomp (D.retU a₀) (D.lenL a₀))).1 α

theorem decomp_sum (a₀ : D.Letter) : ((D.decomp a₀).sum fun _ y => y) = D.lenL a₀ :=
  (Classical.choose_spec (exists_genEigen_decomp (D.retU a₀) (D.lenL a₀))).2

/-- `coef α j = (U − α)^j u_α`. -/
def coef (a₀ : D.Letter) (α : ℂ) (j : ℕ) : Module.Dual ℂ (D.returnSpaceC a₀) :=
  ((D.retU a₀ - α • 1) ^ j) (D.decomp a₀ α)

variable {D}

theorem coef_kill {a₀ : D.Letter} {α : ℂ} {j : ℕ} (hj : D.jdim a₀ ≤ j) : D.coef a₀ α j = 0 := by
  have hy := D.decomp_mem a₀ α
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat,
    LinearMap.mem_ker] at hy
  rw [coef, show j = (j - D.jdim a₀) + D.jdim a₀ by omega, pow_add, Module.End.mul_apply, hy,
    map_zero]

theorem coef_of_not_mem {a₀ : D.Letter} {α : ℂ} (h : α ∉ (D.decomp a₀).support) (j : ℕ) :
    D.coef a₀ α j = 0 := by
  rw [coef, Finsupp.notMem_support_iff.mp h, map_zero]

theorem coef_zero (a₀ : D.Letter) (α : ℂ) : D.coef a₀ α 0 = D.decomp a₀ α := by
  simp [coef]

theorem retU_coef (a₀ : D.Letter) (α : ℂ) (j : ℕ) :
    D.retU a₀ (D.coef a₀ α j) = α • D.coef a₀ α j + D.coef a₀ α (j + 1) := by
  rw [coef, coef, pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  abel

variable (D)

/-- The complex return-length sequence `VL_m` on `𝓡_ℂ`. -/
def seqC (a₀ : D.Letter) (x : D.returnSpaceC a₀) (m : ℕ) : ℂ :=
  ∑ c, (x : D.Letter → ℂ) c * ((D.tile m c).length : ℂ)

variable {D}

/-- The Jordan expansion of `VL_m`. -/
theorem seqC_expand (a₀ : D.Letter) (x : D.returnSpaceC a₀) (m : ℕ) :
    D.seqC a₀ x m = ∑ α ∈ (D.decomp a₀).support, ∑ j ∈ range (D.jdim a₀ + 1),
      ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * D.coef a₀ α j x := by
  rw [seqC, ← D.lenL_retT_pow, ← dualMap_pow_apply, ← D.decomp_sum a₀, Finsupp.sum, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pow_apply_genEigen _ (D.decomp_mem a₀ α) m, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, coef]
  ring

variable (D)

/-- The complex annihilator `Π_α (X − α)^K` of `u|_𝓡`. -/
def annP (a₀ : D.Letter) : ℂ[X] := ∏ α ∈ (D.decomp a₀).support, (X - C α) ^ (D.jdim a₀)

variable {D}

theorem aeval_annP_lenL (a₀ : D.Letter) : aeval (D.retU a₀) (D.annP a₀) (D.lenL a₀) = 0 := by
  rw [← D.decomp_sum a₀, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [annP, ← Finset.mul_prod_erase _ _ hα, mul_comm, map_mul, Module.End.mul_apply]
  have h : aeval (D.retU a₀) ((X - C α) ^ D.jdim a₀) (D.decomp a₀ α) = 0 := by
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact coef_kill le_rfl
  rw [h, map_zero]

/-- A functional on `𝓡_ℂ` vanishing on the return rows vanishes. -/
theorem dual_eq_zero_of_gen {a₀ : D.Letter} {φ : Module.Dual ℂ (D.returnSpaceC a₀)}
    (h : ∀ V (hV : V ∈ D.returnRows a₀), φ ⟨D.castC V, Submodule.subset_span ⟨V, hV, rfl⟩⟩ = 0) :
    φ = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  rw [LinearMap.zero_apply]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨V, hV, rfl⟩ := hy
    exact h V hV
  | zero => exact map_zero φ
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, Submodule.add_mem _ hx hy⟩ : D.returnSpaceC a₀) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, ihx, ihy, add_zero]
  | smul a x hx ih =>
    have e : (⟨a • x, Submodule.smul_mem _ a hx⟩ : D.returnSpaceC a₀) = a • ⟨x, hx⟩ := rfl
    rw [e, map_smul, ih, smul_zero]

variable (D)

/-- The rational return-length sequence `VL_m`. -/
def aQ (m : ℕ) (V : D.Letter → ℚ) : ℚ := V ⬝ᵥ (D.incidenceQ ^ m).mulVec D.lenColQ

theorem incidenceQ_pow (m : ℕ) : D.incidenceQ ^ m = (D.incidence ^ m).map (Int.cast : ℤ → ℚ) := by
  have h := map_pow (Int.castRingHom ℚ).mapMatrix D.incidence m
  simpa [incidenceQ, RingHom.mapMatrix_apply] using h.symm

theorem incidenceQ_pow_mulVec (m : ℕ) :
    (D.incidenceQ ^ m).mulVec D.lenColQ = fun c => ((D.tile m c).length : ℚ) := by
  have h := D.tileLen_eq_pow_mulVec m
  funext c
  have hc := congrFun h c
  have : ((D.tileLen m c : ℤ) : ℚ) = (((D.incidence ^ m).mulVec (D.tileLen 0) c : ℤ) : ℚ) := by
    rw [hc]
  simp only [tileLen, Matrix.mulVec, dotProduct] at this
  push_cast at this
  rw [incidenceQ_pow]
  simp only [Matrix.mulVec, dotProduct, lenColQ, Matrix.map_apply, tileLen]
  push_cast
  exact this.symm

variable {D}

theorem aQ_cast {a₀ : D.Letter} (m : ℕ) {V : D.Letter → ℚ} (hV : V ∈ D.returnSpace a₀) :
    ((D.aQ m V : ℚ) : ℂ) = D.seqC a₀ ⟨D.castC V, D.castC_mem hV⟩ m := by
  rw [aQ, D.incidenceQ_pow_mulVec, seqC]
  simp [dotProduct, castC]

theorem dot_sum_monomials (N : ℕ) (b : ℕ → ℚ) (V : D.Letter → ℚ) (j : ℕ) :
    V ⬝ᵥ (D.incidenceQ ^ j * aeval D.incidenceQ (∑ i ∈ range N, monomial i (b i))).mulVec
      D.lenColQ = ∑ i ∈ range N, b i * D.aQ (i + j) V := by
  rw [map_sum, Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
    ← pow_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, aQ, add_comm j i]

theorem annihilates_sum {a₀ : D.Letter} {g : ℚ[X]} (hg : D.ReturnAnnihilates a₀ g)
    {V : D.Letter → ℚ} (hV : V ∈ D.returnSpace a₀) (j : ℕ) :
    ∑ i ∈ range (g.natDegree + 1), g.coeff i * D.aQ (i + j) V = 0 := by
  have h := hg V hV j
  rwa [as_sum_range' g (g.natDegree + 1) (Nat.lt_succ_self _), dot_sum_monomials] at h

theorem lenL_castC_pow {a₀ : D.Letter} {V : D.Letter → ℚ} (hV : V ∈ D.returnSpace a₀) (i : ℕ) :
    D.lenL a₀ (((D.retT a₀) ^ i) ⟨D.castC V, D.castC_mem hV⟩) = ((D.aQ i V : ℚ) : ℂ) := by
  rw [D.lenL_retT_pow, aQ_cast i hV, seqC]

/-- The return-length recurrence annihilates `u|_𝓡` over `ℂ`. -/
theorem aeval_returnRec_lenL (a₀ : D.Letter) :
    aeval (D.retU a₀) ((D.returnRec a₀).map (algebraMap ℚ ℂ)) (D.lenL a₀) = 0 := by
  apply dual_eq_zero_of_gen
  intro V hV
  have hVs : V ∈ D.returnSpace a₀ := Submodule.subset_span hV
  rw [aeval_dual_apply, natDegree_map]
  have hrec := annihilates_sum (D.returnRec_mem a₀) hVs 0
  have hc := congrArg (fun t : ℚ => (t : ℂ)) hrec
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, add_zero] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_map, lenL_castC_pow hVs i]
  simp

/-- The return-length recurrence divides the complex annihilator `Π_α (X − α)^K`. -/
theorem returnRec_dvd_annP (a₀ : D.Letter) :
    (D.returnRec a₀).map (algebraMap ℚ ℂ) ∣ D.annP a₀ := by
  set q := (D.returnRec a₀).map (algebraMap ℚ ℂ) with hqdef
  have hqm : q.Monic := (D.returnRec_monic a₀).map _
  set p := D.annP a₀ with hpdef
  set s := p %ₘ q with hsdef
  have hs : aeval (D.retU a₀) s (D.lenL a₀) = 0 := by
    have e := modByMonic_add_div p q
    have h1 := aeval_annP_lenL (D := D) a₀
    have hq0 : aeval (D.retU a₀) q (D.lenL a₀) = 0 := aeval_returnRec_lenL a₀
    rw [← hpdef, ← e, mul_comm q, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
      hq0, map_zero, add_zero] at h1
    exact h1
  have hdeg : s.degree < q.degree := degree_modByMonic_lt p hqm
  have hqdeg : q.degree = ((D.returnRec a₀).natDegree : WithBot ℕ) := by
    rw [hqdef, degree_map, degree_eq_natDegree (D.returnRec_monic a₀).ne_zero]
  have hcoef : ∀ i, s.coeff i = 0 := by
    intro i
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (s.coeff i)).mp fun π => ?_
    set N := s.natDegree + 1 with hN
    set sπ : ℚ[X] := ∑ k ∈ range N, monomial k (π (s.coeff k)) with hsπ
    have hcoeffπ : ∀ k, sπ.coeff k = π (s.coeff k) := by
      intro k
      rw [hsπ, finsetSum_coeff]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with hk
      · rfl
      · rw [Finset.mem_range, not_lt] at hk
        rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hann : D.ReturnAnnihilates a₀ sπ := by
      intro V hV j
      rw [hsπ, dot_sum_monomials]
      have hx := congrArg (fun φ : Module.Dual ℂ (D.returnSpaceC a₀) =>
        φ (((D.retT a₀) ^ j) ⟨D.castC V, D.castC_mem hV⟩)) hs
      simp only [LinearMap.zero_apply] at hx
      rw [aeval_dual_apply] at hx
      have hx' : ∑ k ∈ range N, s.coeff k * ((D.aQ (k + j) V : ℚ) : ℂ) = 0 := by
        rw [← hx]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Module.End.mul_apply, ← pow_add, lenL_castC_pow hV]
      have hπ := congrArg π hx'
      rw [map_sum, map_zero] at hπ
      rw [← hπ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (s.coeff k), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hdvd : D.returnRec a₀ ∣ sπ := (D.returnRec_dvd_iff a₀ sπ).mp hann
    have hsπdeg : sπ.degree < (D.returnRec a₀).degree := by
      rw [degree_eq_natDegree (D.returnRec_monic a₀).ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeffπ]
      have hsm : s.coeff m = 0 := by
        have := (degree_lt_iff_coeff_zero s (D.returnRec a₀).natDegree).mp (hqdeg ▸ hdeg)
        exact this m hm
      rw [hsm, map_zero]
    have hzero := eq_zero_of_dvd_of_degree_lt hdvd hsπdeg
    rw [← hcoeffπ, hzero, coeff_zero]
  have hs0 : s = 0 := Polynomial.ext fun i => by rw [hcoef i, coeff_zero]
  exact (modByMonic_eq_zero_iff_dvd hqm).mp hs0

/-- Every root of the return-length recurrence carries a nonzero component `u_α`. -/
theorem mem_support_of_returnRoots {a₀ : D.Letter} {z : ℂ} (hz : z ∈ D.returnRoots a₀) :
    z ∈ (D.decomp a₀).support := by
  have hz' := (D.mem_returnRoots_iff a₀ z).mp hz
  obtain ⟨t, ht⟩ := returnRec_dvd_annP (D := D) a₀
  have hp : (D.annP a₀).eval z = 0 := by
    rw [ht, eval_mul, eval_map, ← aeval_def, hz', zero_mul]
  rw [annP, eval_prod] at hp
  obtain ⟨α, hα, h0⟩ := Finset.prod_eq_zero_iff.mp hp
  rw [eval_pow, eval_sub, eval_X, eval_C] at h0
  rwa [sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)]

end MorphicPresentation

end

end GelfondSarnak.Morphic
