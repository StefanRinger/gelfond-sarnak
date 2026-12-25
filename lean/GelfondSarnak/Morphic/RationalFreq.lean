import GelfondSarnak.Morphic.MajorTransfer
import GelfondSarnak.Morphic.DilationComponents
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational frequencies of Lemma d:short-projected: reduction to frequency zero

Paper, proof of Lemma d:short-projected, major arcs: "For `q ≤ W`, expand `e(an/q)` over its
`q` residue classes. For a class `r`, put `d = (r,q)`; the character expansion in
[OAI, Lemmas 18.2–18.3], with modulus `q/d` and dilation `d`, has absolute coefficient mass at
most `2^{ω(d)} ≤ q`. Its normalized multiplicative summands are one-bounded and agree with a
character outside the primes of `q`. They are periodic modulo `q²` … Thus the total coefficient
mass is at most `q²`, and every summand is among the permitted periodic multipliers."

* `shortAvg_freq_eq`: on the support of the residue coordinates, `e(hb/q)` is the quotient of the
  residue phases `e(b(n+h)/q)` and `e(bn/q)`, so `L_{H,b/q}F` and `L_{H,0}(e(b·/q)F)` have the same
  modulus;
* `resIndicator_eq_sum`: the `LambertDigits` residue expansion
  (`ResidueIndicatorComponentsStatement`) on the residues.

The bound at rational frequencies is `rationalShortSqrt_of` in `MajorSqrt.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### The short sum as a linear map -/

section Lin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : E →ₗᵢ[ℂ] E)

/-- `L_{H,α} = ∑_{j<H} H⁻¹ e((j+1)α) U^{j+1}` as a linear map. -/
def shortLin (H : ℕ) (α : ℝ) : E →ₗ[ℂ] E :=
  ∑ j ∈ Finset.range H, shortCoeff H α j • (U.toLinearMap ^ (j + 1))

theorem shortLin_apply (H : ℕ) (α : ℝ) (v : E) :
    shortLin U H α v = ∑ j ∈ Finset.range H, shortCoeff H α j • (⇑U)^[j + 1] v := by
  simp only [shortLin, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.pow_apply,
    LinearIsometry.coe_toLinearMap]

end Lin

/-! ### Residues on the support -/

theorem resFun_eq_of_res {q : ℕ} (hq : 1 ≤ q) {G : Fin q → ℂ} (hG : ∀ r, ‖G r‖ ≤ 1)
    {ω : ModelPt} {s : Fin q} (hs : ω.2.1 (q - 1) = rootQ q ^ (s : ℕ)) :
    resFun q G ω = G s := by
  rw [resFun_rootQ_pow hq hG hs]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt s.isLt)

theorem res_modelShift_iterate {q : ℕ} (hq : 1 ≤ q) (ω : ModelPt) (k : ℕ) {s : ℕ}
    (hs : ω.2.1 (q - 1) = rootQ q ^ s) :
    (modelShift^[k] ω).2.1 (q - 1) = rootQ q ^ (s + k) := by
  rw [modelShift_iterate_res, hs, Nat.sub_add_cancel hq, pow_add]

/-- The indicator of the residue class `r` modulo `q`. -/
def resIndicator (q r : ℕ) : Fin q → ℂ := fun s => if (s : ℕ) = r then 1 else 0

theorem norm_resIndicator_le (q r : ℕ) (s : Fin q) : ‖resIndicator q r s‖ ≤ 1 := by
  unfold resIndicator
  split_ifs <;> simp

/-- The residue phases `s ↦ e(bs/q)`. -/
def freqPhase (q : ℕ) (b : ℤ) : Fin q → ℂ := fun s => ephase ((b : ℝ) * ((s : ℕ) : ℝ) / q)

theorem norm_freqPhase_le (q : ℕ) (b : ℤ) (s : Fin q) : ‖freqPhase q b s‖ ≤ 1 := by
  rw [freqPhase, norm_ephase]

theorem ephase_mod (b : ℤ) {q : ℕ} (hq : 1 ≤ q) (x : ℕ) :
    ephase ((b : ℝ) * ((x % q : ℕ) : ℝ) / q) = ephase ((b : ℝ) * (x : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hx : (x : ℝ) = ((x % q : ℕ) : ℝ) + q * ((x / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div x q).symm
  have hz : ((b * ((x / q : ℕ) : ℤ) : ℤ) : ℝ) = (b : ℝ) * ((x / q : ℕ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast]
  have e : (b : ℝ) * (x : ℝ) / q =
      (b : ℝ) * ((x % q : ℕ) : ℝ) / q + ((b * ((x / q : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [hz, hx]; field_simp
  rw [e, ephase_add, ephase_int, mul_one]

theorem norm_resFun_freqPhase {q : ℕ} (hq : 1 ≤ q) (b : ℤ) {ω : ModelPt}
    (hω : ω ∈ resSupport q) : ‖resFun q (freqPhase q b) ω‖ = 1 := by
  obtain ⟨s, hs⟩ := hω
  rw [resFun_eq_of_res hq (norm_freqPhase_le q b) hs.symm, freqPhase, norm_ephase]

/-- Removal of the rational frequency on the support of the residue coordinates:
`L_{H,0}(e(b·/q)F) = e(bn/q) L_{H,b/q}F`. -/
theorem shortAvg_freq_eq {q : ℕ} (hq : 1 ≤ q) (b : ℤ) (H : ℕ) (X : ModelPt → ℂ) {ω : ModelPt}
    (hω : ω ∈ resSupport q) :
    shortAvg H 0 (fun ω => resFun q (freqPhase q b) ω * X ω) ω =
      resFun q (freqPhase q b) ω * shortAvg H ((b : ℝ) / q) X ω := by
  obtain ⟨s, hs⟩ := hω
  have hk : ∀ k : ℕ, resFun q (freqPhase q b) (modelShift^[k] ω) =
      resFun q (freqPhase q b) ω * ephase ((k : ℝ) * ((b : ℝ) / q)) := by
    intro k
    have h1 := res_modelShift_iterate hq ω k hs.symm
    rw [resFun_rootQ_pow hq (norm_freqPhase_le q b) h1,
      resFun_eq_of_res hq (norm_freqPhase_le q b) hs.symm]
    simp only [freqPhase]
    rw [ephase_mod b hq, ← ephase_add]
    congr 1
    push_cast; ring
  unfold shortAvg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [hk]
  have e : ephase (((j + 1 : ℕ) : ℝ) * ((b : ℝ) / q)) =
      Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * ((b : ℝ) / q)) * Complex.I) := by
    unfold ephase
    rw [show 2 * π * (((j + 1 : ℕ) : ℝ) * ((b : ℝ) / q)) =
      2 * π * ((j + 1 : ℕ) : ℝ) * ((b : ℝ) / q) by ring]
  rw [e]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  ring

/-- `e(bs/q) = ∑_r e(br/q) 1_{s = r}` on the support of the residue coordinates. -/
theorem resFun_freqPhase_eq_sum {q : ℕ} (hq : 1 ≤ q) (b : ℤ) {ω : ModelPt}
    (hω : ω ∈ resSupport q) :
    resFun q (freqPhase q b) ω =
      ∑ r ∈ Finset.range q, ephase ((b : ℝ) * (r : ℝ) / q) * resFun q (resIndicator q r) ω := by
  obtain ⟨s, hs⟩ := hω
  rw [resFun_eq_of_res hq (norm_freqPhase_le q b) hs.symm]
  simp_rw [resFun_eq_of_res hq (norm_resIndicator_le q _) hs.symm]
  simp only [resIndicator, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr s.isLt)]
  rfl

/-! ### The expansion of one residue class -/

/-- The index set `χ mod q/(r,q)`, `E ⊆` primes of `(r,q)`. -/
def compIdx (q r : ℕ) : Finset (DirichletCharacter ℂ (q / r.gcd q) × Finset ℕ) :=
  Finset.univ ×ˢ (r.gcd q).primeFactors.powerset

/-- The coefficients of the `LambertDigits` residue expansion. -/
def compCoef (q r : ℕ) (x : DirichletCharacter ℂ (q / r.gcd q) × Finset ℕ) : ℂ :=
  ((q / r.gcd q).totient : ℂ)⁻¹ * (conj (naturalCharacter x.1 (r / r.gcd q)) * (-1 : ℂ) ^ x.2.card)

/-- The summands of the `LambertDigits` residue expansion, on the residues (`s ↦ s + q ≥ 1`). -/
def compFun (q r : ℕ) (x : DirichletCharacter ℂ (q / r.gcd q) × Finset ℕ) : Fin q → ℂ :=
  fun s => dilationComponent (r.gcd q) (naturalCharacter x.1) x.2 ((s : ℕ) + q)

theorem norm_compFun_le (q r : ℕ) (x : DirichletCharacter ℂ (q / r.gcd q) × Finset ℕ)
    (s : Fin q) : ‖compFun q r x s‖ ≤ 1 :=
  norm_dilationComponent_le _ _ _ _

theorem resIndicator_eq_sum (hres : ResidueIndicatorComponentsStatement) {q r : ℕ} (hq : 1 ≤ q)
    (hr : r < q) (s : Fin q) :
    resIndicator q r s = ∑ x ∈ compIdx q r, compCoef q r x * compFun q r x s := by
  have h := hres q r ((s : ℕ) + q) (by omega) (by omega)
  have e1 : ((s : ℕ) + q) % q = (s : ℕ) := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
  have e2 : r % q = r := Nat.mod_eq_of_lt hr
  rw [e1, e2] at h
  rw [resIndicator, h, compIdx, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp only [compCoef, compFun]
  ring

theorem norm_compCoef_le (q r : ℕ) (x : DirichletCharacter ℂ (q / r.gcd q) × Finset ℕ) :
    ‖compCoef q r x‖ ≤ ((q / r.gcd q).totient : ℝ)⁻¹ := by
  rw [compCoef, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, mul_one, Complex.norm_conj]
  exact mul_le_of_le_one_right (by positivity) (norm_naturalCharacter_le _ _)

theorem gcd_facts {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    r.gcd q ≠ 0 ∧ 1 ≤ q / r.gcd q ∧ r.gcd q * (q / r.gcd q) = q ∧ r.gcd q ≤ q := by
  have hg : 0 < r.gcd q := Nat.gcd_pos_of_pos_right r (by omega)
  have hle : r.gcd q ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r q)
  exact ⟨hg.ne', Nat.div_pos hle hg, Nat.mul_div_cancel' (Nat.gcd_dvd_right r q), hle⟩

/-- The absolute coefficient mass of one residue class is at most `2^{ω((r,q))} ≤ q`. -/
theorem sum_norm_compCoef_le {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ∑ x ∈ compIdx q r, ‖compCoef q r x‖ ≤ q := by
  obtain ⟨hg0, hm, -, hle⟩ := gcd_facts hq r
  have : NeZero (q / r.gcd q) := ⟨by omega⟩
  have : NeZero ((Monoid.exponent (ZMod (q / r.gcd q))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hφ : (0 : ℝ) < (q / r.gcd q).totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hcard : (compIdx q r).card =
      (q / r.gcd q).totient * 2 ^ (r.gcd q).primeFactors.card := by
    rw [compIdx, Finset.card_product, Finset.card_univ, Finset.card_powerset,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  calc ∑ x ∈ compIdx q r, ‖compCoef q r x‖
      ≤ ∑ _x ∈ compIdx q r, ((q / r.gcd q).totient : ℝ)⁻¹ :=
        Finset.sum_le_sum fun x _ => norm_compCoef_le q r x
    _ = ((2 ^ (r.gcd q).primeFactors.card : ℕ) : ℝ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ (r.gcd q : ℝ) := by exact_mod_cast two_pow_card_primeFactors_le hg0
    _ ≤ q := by exact_mod_cast hle

theorem compFun_props {q : ℕ} (hq : 1 ≤ q) (r : ℕ)
    (x : DirichletCharacter ℂ (q / r.gcd q) × Finset ℕ) :
    IsCharLike (dilationComponent (r.gcd q) (naturalCharacter x.1) x.2) ∧
      ∀ n, 1 ≤ n → dilationComponent (r.gcd q) (naturalCharacter x.1) x.2 (n + q) =
        dilationComponent (r.gcd q) (naturalCharacter x.1) x.2 n := by
  obtain ⟨hg0, hm, hmul, -⟩ := gcd_facts hq r
  refine ⟨isCharLike_dilationComponent x.1 _ x.2 hm, fun n hn => ?_⟩
  refine dilationComponent_modEq x.1 _ x.2 hg0 (by omega) (by omega) ?_
  rw [hmul]
  simp [Nat.ModEq]

/-! ### `L²` bookkeeping -/

theorem ae_coeFn_sum {ξ : Measure ModelPt} {ι : Type*} {s : Finset ι} {v : ι → Lp ℂ 2 ξ}
    {f : ι → ModelPt → ℂ} (hv : ∀ i ∈ s, (v i : ModelPt → ℂ) =ᵐ[ξ] f i) :
    ((∑ i ∈ s, v i : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ] fun ω => ∑ i ∈ s, f i ω := by
  have h2 : ∀ᵐ ω ∂ξ, ∀ i ∈ s, (v i : ModelPt → ℂ) ω = f i ω :=
    (Filter.eventually_all_finset s).mpr hv
  filter_upwards [Lp.coeFn_fun_finsetSum s v, h2] with ω e1 e2
  rw [e1]
  exact Finset.sum_congr rfl e2

/-- One residue class `r`: an `L²` function equal to `1_{n ≡ r (q)} X`, whose image under a
linear map `T` is bounded by `q s₀` when `T` maps every permitted periodic multiple of `V` into
the ball of radius `s₀`. -/
theorem residueClass_bound (hres : ResidueIndicatorComponentsStatement) {ξ : Measure ModelPt}
    (T : Lp ℂ 2 ξ →ₗ[ℂ] Lp ℂ 2 ξ) (V : Lp ℂ 2 ξ) (X : ModelPt → ℂ) (hV : (V : ModelPt → ℂ) =ᵐ[ξ] X)
    {q : ℕ} (hq : 1 ≤ q) (hsupp : ∀ᵐ ω ∂ξ, ω ∈ resSupport q) {r : ℕ} (hr : r < q) {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀)
    (hcomp : ∀ g : ℕ → ℂ, IsCharLike g → (∀ n, 1 ≤ n → g (n + q) = g n) →
      ‖T (mulOp (continuous_resFun q (fun s : Fin q => g ((s : ℕ) + q))).aestronglyMeasurable
        (norm_resFun_le q _) V)‖ ≤ s₀) :
    ∃ W : Lp ℂ 2 ξ, ((W : ModelPt → ℂ) =ᵐ[ξ] fun ω => resFun q (resIndicator q r) ω * X ω) ∧
      ‖T W‖ ≤ q * s₀ := by
  set M : DirichletCharacter ℂ (q / r.gcd q) × Finset ℕ → Lp ℂ 2 ξ := fun x =>
    mulOp (continuous_resFun q (compFun q r x)).aestronglyMeasurable (norm_resFun_le q _) V
    with hM
  refine ⟨∑ x ∈ compIdx q r, compCoef q r x • M x, ?_, ?_⟩
  · have hMx : ∀ x ∈ compIdx q r, ((compCoef q r x • M x : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ]
        fun ω => compCoef q r x * (resFun q (compFun q r x) ω * X ω) := by
      intro x _
      filter_upwards [Lp.coeFn_smul (compCoef q r x) (M x),
        mulOp_ae (continuous_resFun q (compFun q r x)).aestronglyMeasurable
          (norm_resFun_le q _) V, hV] with ω e1 e2 e3
      rw [e1, Pi.smul_apply, hM, e2, e3, smul_eq_mul]
    filter_upwards [ae_coeFn_sum hMx, hsupp] with ω e1 hω
    rw [e1]
    obtain ⟨s, hs⟩ := hω
    rw [resFun_eq_of_res hq (norm_resIndicator_le q r) hs.symm, resIndicator_eq_sum hres hq hr s,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [resFun_eq_of_res hq (norm_compFun_le q r x) hs.symm]
    ring
  · rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ compIdx q r, ‖T (compCoef q r x • M x)‖
        = ∑ x ∈ compIdx q r, ‖compCoef q r x‖ * ‖T (M x)‖ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_smul, norm_smul]
      _ ≤ ∑ x ∈ compIdx q r, ‖compCoef q r x‖ * s₀ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          obtain ⟨h1, h2⟩ := compFun_props hq r x
          exact hcomp _ h1 h2
      _ = (∑ x ∈ compIdx q r, ‖compCoef q r x‖) * s₀ := by rw [Finset.sum_mul]
      _ ≤ q * s₀ := mul_le_mul_of_nonneg_right (sum_norm_compCoef_le hq r) hs₀

end

end GelfondSarnak.Morphic
