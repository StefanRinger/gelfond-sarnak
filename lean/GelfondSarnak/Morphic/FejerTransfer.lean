import GelfondSarnak.Morphic.Spectral
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transfer of fourth moments to a spectral measure with small arc masses

Paper, proof of Proposition d:projected-flatness, the centering terms: "To transfer this
integral to `σ_V`, convolve `|Q_M|⁴` with `2F_{2L} − F_L`, where `F_L` is the Fejér kernel and
`L = ⌈10hM⌉`. Its Fourier coefficients are one on the support of this polynomial, and its modulus
is `O_h(M(1+M‖t‖)⁻²)`. Partition into arcs of length `1/M` and use (d:arc-mass) to get
`∫|Q_M|⁴ dσ_V ≪ M (log M)^{−1/100} ∫_𝕋 |Q_M|⁴`."

We use the kernel `K = |D_{2L}|² − |D_L|²` with the Dirichlet sum `D_N(t) = ∑_{j<N} e(jt)`
(`|D_N|² = N F_N`); its Fourier coefficients are `L` on `[−L, L]`.

* `integral_fourier_haar`: `∫ e(nt) dt = [n = 0]`;
* `reproduce_trigPoly`: `L P(α) = ∫ P(β) K(α − β) dβ` for `P` of degree at most `L`;
* `norm_dirichletSum_mul_le`: `|D_N(t)| ≤ 1/(2‖t‖)`;
* `integral_abs_fejerKernel_le`: `∫ |K(α − β)| dσ(α) ≤ (10L² + 2M²) m` if every arc of length `1/M`
  has `σ`-mass at most `m` and `M ≤ L`;
* `integral_le_of_arcMass`: `∫ P dσ ≤ (10L + 2M) m ∫ P` for real `P ≥ 0` of degree at most `L`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory AddCircle Filter
open scoped BigOperators ComplexConjugate Real

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- Haar probability on `𝕋`. -/
abbrev haarT : Measure Circle1 := haarAddCircle

theorem integral_fourier_haar (n : ℤ) :
    ∫ t, fourier n t ∂haarT = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  rw [fourierCoeff] at h
  simp only [neg_zero, fourier_zero, one_smul] at h
  rw [h, Pi.single_apply]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, Ne.symm hn]

theorem fourier_sub_apply (m : ℤ) (α β : Circle1) :
    fourier m (α - β) = fourier m α * fourier (-m) β := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add,
    Circle.coe_mul, neg_smul, smul_neg]

theorem integrable_of_continuous_T {f : Circle1 → ℂ} (hf : Continuous f) (μ : Measure Circle1)
    [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- A trigonometric polynomial `∑_{m∈S} b_m e(mt)`. -/
def trigPoly (S : Finset ℤ) (b : ℤ → ℂ) (t : Circle1) : ℂ := ∑ m ∈ S, b m * fourier m t

theorem continuous_trigPoly (S : Finset ℤ) (b : ℤ → ℂ) : Continuous (trigPoly S b) :=
  continuous_finsetSum _ fun m _ => continuous_const.mul (fourier m).continuous

theorem integral_trigPoly_mul_fourier (S : Finset ℤ) (b : ℤ → ℂ) (n : ℤ) :
    ∫ t, trigPoly S b t * fourier (-n) t ∂haarT = if n ∈ S then b n else 0 := by
  unfold trigPoly
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  swap
  · intro m _
    exact integrable_of_continuous_T
      ((continuous_const.mul (fourier m).continuous).mul (fourier (-n)).continuous) _
  have : ∀ m ∈ S, ∫ t, b m * fourier m t * fourier (-n) t ∂haarT =
      if m = n then b m else 0 := by
    intro m _
    simp_rw [mul_assoc, ← fourier_add]
    rw [integral_const_mul, integral_fourier_haar]
    by_cases h : m = n
    · simp [h]
    · have : m + -n ≠ 0 := fun h' => h (by omega)
      simp [h, this]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']

/-! ### The Dirichlet sum and the kernel -/

/-- `D_N(t) = ∑_{j<N} e(jt)`. -/
def dirichletSum (N : ℕ) (t : Circle1) : ℂ := ∑ j ∈ Finset.range N, fourier (j : ℤ) t

theorem continuous_dirichletSum (N : ℕ) : Continuous (dirichletSum N) :=
  continuous_finsetSum _ fun j _ => (fourier (j : ℤ)).continuous

theorem normSq_dirichletSum (N : ℕ) (t : Circle1) :
    ((‖dirichletSum N t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N, fourier ((j : ℤ) - j') t := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', dirichletSum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

/-- The number of pairs `(j, j') ∈ [0,N)²` with `j − j' = m` is `(N − |m|)₊`. -/
theorem card_diff_eq (N : ℕ) (m : ℤ) :
    ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - p.2 = m)).card =
      ((N : ℤ) - |m|).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have e : (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - p.2 = (a : ℤ)) =
        (Finset.range (N - a)).image (fun x => (x + a, x)) := by
      ext ⟨j, j'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨j', by omega, by omega, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        push_cast; ring
    rw [e, Finset.card_image_of_injective _ (fun x y h => by simpa using congrArg Prod.snd h),
      Finset.card_range, abs_of_nonneg hm]
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, m = -(a : ℤ) := ⟨(-m).toNat, by omega⟩
    subst ha
    have e : (Finset.range N ×ˢ Finset.range N).filter
        (fun p => (p.1 : ℤ) - p.2 = -(a : ℤ)) =
        (Finset.range (N - a)).image (fun x => (x, x + a)) := by
      ext ⟨j, j'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨j, by omega, rfl, by omega⟩
      · rintro ⟨x, hx, rfl, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        push_cast; ring
    rw [e, Finset.card_image_of_injective _ (fun x y h => by simpa using congrArg Prod.fst h),
      Finset.card_range]
    rw [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ a)]
    omega

/-- `∑_{j,j'<N} g(j − j') = ∑_m (N − |m|)₊ g(m)` for `g` supported in `[−L, L]`. -/
theorem sum_diff_eq (N L : ℕ) (g : ℤ → ℂ)
    (hg : ∀ m, m ∉ Finset.Icc (-(L : ℤ)) L → g m = 0) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N, g ((j : ℤ) - j') =
      ∑ m ∈ Finset.Icc (-(L : ℤ)) L, ((((N : ℤ) - |m|).toNat : ℕ) : ℂ) * g m := by
  have h1 : ∀ j j' : ℕ, g ((j : ℤ) - j') = ∑ m ∈ Finset.Icc (-(L : ℤ)) L,
      if (j : ℤ) - j' = m then g m else 0 := by
    intro j j'
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hg _ h
  simp_rw [h1]
  rw [← Finset.sum_product']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_diff_eq, nsmul_eq_mul]

/-- The kernel `K = |D_{2L}|² − |D_L|²`. -/
def fejerKernel (L : ℕ) (t : Circle1) : ℝ := ‖dirichletSum (2 * L) t‖ ^ 2 - ‖dirichletSum L t‖ ^ 2

theorem continuous_fejerKernel (L : ℕ) : Continuous (fejerKernel L) :=
  ((continuous_dirichletSum _).norm.pow 2).sub ((continuous_dirichletSum _).norm.pow 2)

/-- Reproducing property: `L P(α) = ∫ P(β) K(α − β) dβ` for `P` of degree at most `L`. -/
theorem reproduce_trigPoly {L : ℕ} {S : Finset ℤ} (hS : S ⊆ Finset.Icc (-(L : ℤ)) L)
    (b : ℤ → ℂ) (α : Circle1) :
    (L : ℂ) * trigPoly S b α =
      ∫ β, trigPoly S b β * (fejerKernel L (α - β) : ℂ) ∂haarT := by
  have hK : ∀ N : ℕ, ∀ β : Circle1, ((‖dirichletSum N (α - β)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
        fourier ((j : ℤ) - j') α * fourier (-((j : ℤ) - j')) β := by
    intro N β
    rw [normSq_dirichletSum]
    simp_rw [fourier_sub_apply]
  have hI : ∀ N : ℕ, ∫ β, trigPoly S b β * ((‖dirichletSum N (α - β)‖ ^ 2 : ℝ) : ℂ) ∂haarT =
      ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
        (if (j : ℤ) - j' ∈ S then b ((j : ℤ) - j') * fourier ((j : ℤ) - j') α else 0) := by
    intro N
    simp_rw [hK, Finset.mul_sum]
    have hint : ∀ j j' : ℕ, Integrable (fun β => trigPoly S b β *
        (fourier ((j : ℤ) - j') α * fourier (-((j : ℤ) - j')) β)) haarT := fun j j' =>
      integrable_of_continuous_T ((continuous_trigPoly S b).mul
        (continuous_const.mul (fourier _).continuous)) _
    rw [integral_finsetSum]
    swap
    · intro j _
      exact integrable_finsetSum _ fun j' _ => hint j j'
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum]
    swap
    · intro j' _
      exact hint j j'
    refine Finset.sum_congr rfl fun j' _ => ?_
    have e : ∀ β, trigPoly S b β * (fourier ((j : ℤ) - j') α * fourier (-((j : ℤ) - j')) β) =
        fourier ((j : ℤ) - j') α * (trigPoly S b β * fourier (-((j : ℤ) - j')) β) :=
      fun β => by ring
    simp_rw [e]
    rw [integral_const_mul, integral_trigPoly_mul_fourier]
    split_ifs <;> ring
  set g : ℤ → ℂ := fun m => if m ∈ S then b m * fourier m α else 0 with hg
  have hgsupp : ∀ m, m ∉ Finset.Icc (-(L : ℤ)) L → g m = 0 := fun m hm => by
    simp only [hg]
    rw [if_neg fun h => hm (hS h)]
  have hsplit : ∀ β, trigPoly S b β * (fejerKernel L (α - β) : ℂ) =
      trigPoly S b β * ((‖dirichletSum (2 * L) (α - β)‖ ^ 2 : ℝ) : ℂ) -
        trigPoly S b β * ((‖dirichletSum L (α - β)‖ ^ 2 : ℝ) : ℂ) := fun β => by
    rw [fejerKernel, Complex.ofReal_sub]; ring
  simp_rw [hsplit]
  have hint2 : ∀ N : ℕ, Integrable (fun β => trigPoly S b β *
      ((‖dirichletSum N (α - β)‖ ^ 2 : ℝ) : ℂ)) haarT := fun N =>
    integrable_of_continuous_T ((continuous_trigPoly S b).mul
      (Complex.continuous_ofReal.comp (((continuous_dirichletSum _).comp
        (continuous_const.sub continuous_id)).norm.pow 2))) _
  rw [integral_sub (hint2 _) (hint2 _), hI, hI]
  have e2 := sum_diff_eq (2 * L) L g hgsupp
  have e1 := sum_diff_eq L L g hgsupp
  simp only [hg] at e1 e2
  rw [e2, e1, ← Finset.sum_sub_distrib]
  have hfin : ∀ m ∈ Finset.Icc (-(L : ℤ)) L,
      ((((2 * L : ℕ) : ℤ) - |m|).toNat : ℂ) * g m - ((((L : ℕ) : ℤ) - |m|).toNat : ℂ) * g m =
        (L : ℂ) * g m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm' : |m| ≤ L := abs_le.mpr hm
    have e : ((((2 * L : ℕ) : ℤ) - |m|).toNat : ℂ) - ((((L : ℕ) : ℤ) - |m|).toNat : ℂ) =
        (L : ℂ) := by
      have h1 : (((2 * L : ℕ) : ℤ) - |m|).toNat = (((L : ℕ) : ℤ) - |m|).toNat + L := by
        push_cast; omega
      rw [h1]; push_cast; ring
    rw [← sub_mul, e]
  rw [Finset.sum_congr rfl hfin, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_subset hS (f := g) (fun m _ hm => by simp only [hg]; rw [if_neg hm])]
  unfold trigPoly
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [hg]
  rw [if_pos hm]

/-! ### Bounds for the kernel -/

theorem norm_fourier_apply (n : ℤ) (t : Circle1) : ‖fourier n t‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem norm_dirichletSum_le_card (N : ℕ) (t : Circle1) : ‖dirichletSum N t‖ ≤ N := by
  unfold dirichletSum
  calc ‖∑ j ∈ Finset.range N, fourier (j : ℤ) t‖ ≤ ∑ j ∈ Finset.range N, ‖fourier (j : ℤ) t‖ :=
        norm_sum_le _ _
    _ = N := by simp [norm_fourier_apply]

theorem dirichletSum_mul (N : ℕ) (t : Circle1) :
    dirichletSum N t * (fourier 1 t - 1) = fourier (N : ℤ) t - 1 := by
  have h : ∀ j : ℕ, fourier (j : ℤ) t * fourier 1 t = fourier ((j + 1 : ℕ) : ℤ) t := by
    intro j; rw [← fourier_add]; push_cast; rfl
  calc dirichletSum N t * (fourier 1 t - 1)
      = ∑ j ∈ Finset.range N, (fourier ((j + 1 : ℕ) : ℤ) t - fourier (j : ℤ) t) := by
        rw [dirichletSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_sub, h, mul_one]
    _ = fourier (N : ℤ) t - fourier ((0 : ℕ) : ℤ) t :=
        Finset.sum_range_sub (fun j : ℕ => fourier (j : ℤ) t) N
    _ = fourier (N : ℤ) t - 1 := by rw [Nat.cast_zero, fourier_zero]

/-- Every point of `𝕋` has a representative `x` with `|x| = ‖t‖`. -/
theorem exists_rep (t : Circle1) : ∃ x : ℝ, ((x : ℝ) : Circle1) = t ∧ |x| = ‖t‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨y - round y, ?_, ?_⟩
  · refine QuotientAddGroup.eq_iff_sub_mem.mpr ?_
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-round y, ?_⟩
    simp
  · have := AddCircle.norm_eq (p := (1 : ℝ)) (x := y)
    simp only [inv_one, one_mul, mul_one] at this
    rw [← this]

theorem four_mul_norm_le (t : Circle1) : 4 * ‖t‖ ≤ ‖fourier 1 t - 1‖ := by
  obtain ⟨x, rfl, hx⟩ := exists_rep t
  have hhalf : |x| ≤ 1 / 2 := by
    rw [hx]
    have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := ((x : ℝ) : Circle1)) one_ne_zero
    simpa using this
  rw [fourier_coe_apply]
  have e : 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
      Complex.I * ((2 * π * x : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two, ← hx]
  have e2 : 2 * π * x / 2 = π * x := by ring
  rw [e2]
  have hs : 2 * |x| ≤ |Real.sin (π * x)| := by
    have hpx : π * |x| ≤ π / 2 := by
      have := Real.pi_pos
      nlinarith
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ π * |x|) hpx
    have h2 : 2 / π * (π * |x|) = 2 * |x| := by field_simp
    rw [h2] at h1
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h] at h1 ⊢
      exact h1.trans (le_abs_self _)
    · rw [abs_of_neg h] at h1 ⊢
      have : Real.sin (π * -x) = -Real.sin (π * x) := by rw [mul_neg, Real.sin_neg]
      rw [this] at h1
      exact h1.trans (neg_le_abs _)
  linarith

/-- `|D_N(t)| · 4‖t‖ ≤ 2`, i.e. `|D_N(t)| ≤ 1/(2‖t‖)`. -/
theorem norm_dirichletSum_mul_le (N : ℕ) (t : Circle1) :
    ‖dirichletSum N t‖ * (4 * ‖t‖) ≤ 2 := by
  have h := dirichletSum_mul N t
  have h1 : ‖dirichletSum N t‖ * ‖fourier 1 t - 1‖ ≤ 2 := by
    rw [← norm_mul, h]
    calc ‖fourier (N : ℤ) t - 1‖ ≤ ‖fourier (N : ℤ) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_fourier_apply, norm_one]; norm_num
  exact (mul_le_mul_of_nonneg_left (four_mul_norm_le t) (norm_nonneg _)).trans h1

theorem abs_fejerKernel_le_sq (L : ℕ) (t : Circle1) : |fejerKernel L t| ≤ 5 * (L : ℝ) ^ 2 := by
  unfold fejerKernel
  have h1 := norm_dirichletSum_le_card (2 * L) t
  have h2 := norm_dirichletSum_le_card L t
  have h1' : ‖dirichletSum (2 * L) t‖ ^ 2 ≤ (2 * L : ℝ) ^ 2 := by
    push_cast at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' : ‖dirichletSum L t‖ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖dirichletSum (2 * L) t‖, sq_nonneg ‖dirichletSum L t‖]

theorem abs_fejerKernel_mul_le (L : ℕ) (t : Circle1) :
    |fejerKernel L t| * (2 * ‖t‖ ^ 2) ≤ 1 := by
  unfold fejerKernel
  have h1 := norm_dirichletSum_mul_le (2 * L) t
  have h2 := norm_dirichletSum_mul_le L t
  have ht := norm_nonneg t
  have hd1 := norm_nonneg (dirichletSum (2 * L) t)
  have hd2 := norm_nonneg (dirichletSum L t)
  have s1 : ‖dirichletSum (2 * L) t‖ ^ 2 * ‖t‖ ^ 2 ≤ 1 / 4 := by
    have : (‖dirichletSum (2 * L) t‖ * ‖t‖) ≤ 1 / 2 := by linarith
    have h0 : 0 ≤ ‖dirichletSum (2 * L) t‖ * ‖t‖ := mul_nonneg hd1 ht
    nlinarith
  have s2 : ‖dirichletSum L t‖ ^ 2 * ‖t‖ ^ 2 ≤ 1 / 4 := by
    have : (‖dirichletSum L t‖ * ‖t‖) ≤ 1 / 2 := by linarith
    have h0 : 0 ≤ ‖dirichletSum L t‖ * ‖t‖ := mul_nonneg hd2 ht
    nlinarith
  have hab : |‖dirichletSum (2 * L) t‖ ^ 2 - ‖dirichletSum L t‖ ^ 2| ≤
      ‖dirichletSum (2 * L) t‖ ^ 2 + ‖dirichletSum L t‖ ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖dirichletSum (2 * L) t‖,
      sq_nonneg ‖dirichletSum L t‖]
  calc |‖dirichletSum (2 * L) t‖ ^ 2 - ‖dirichletSum L t‖ ^ 2| * (2 * ‖t‖ ^ 2)
      ≤ (‖dirichletSum (2 * L) t‖ ^ 2 + ‖dirichletSum L t‖ ^ 2) * (2 * ‖t‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hab (by positivity)
    _ ≤ 1 := by nlinarith

/-! ### Arcs and shells -/

/-- The arc `[x, x + ℓ]` on `𝕋`. -/
def arc (x ℓ : ℝ) : Set Circle1 := ((↑) : ℝ → Circle1) '' Set.Icc x (x + ℓ)

/-- The shell `{α : j/M ≤ ‖α − β‖ < (j+1)/M}` around `β`. -/
def shell (M : ℝ) (β : Circle1) (j : ℕ) : Set Circle1 :=
  {α | (j : ℝ) / M ≤ ‖α - β‖ ∧ ‖α - β‖ < (j + 1) / M}

theorem measurableSet_shell (M : ℝ) (β : Circle1) (j : ℕ) : MeasurableSet (shell M β j) := by
  have hc : Continuous fun α : Circle1 => ‖α - β‖ := (continuous_id.sub continuous_const).norm
  exact (isClosed_le continuous_const hc).measurableSet.inter
    (isOpen_lt hc continuous_const).measurableSet

theorem shell_subset {M : ℝ} (hM : 0 < M) (b : ℝ) (j : ℕ) :
    shell M (b : Circle1) j ⊆ arc (b + j / M) (1 / M) ∪ arc (b - (j + 1) / M) (1 / M) := by
  intro α hα
  obtain ⟨x, hx, hxn⟩ := exists_rep (α - (b : Circle1))
  have hα' : (((b + x : ℝ) : Circle1)) = α := by
    rw [QuotientAddGroup.mk_add, hx]; abel
  obtain ⟨h1, h2⟩ := hα
  rw [← hxn] at h1 h2
  have e : ((j : ℝ) + 1) / M = j / M + 1 / M := by rw [add_div]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at h1 h2
    left
    exact ⟨b + x, ⟨by linarith, by linarith⟩, hα'⟩
  · rw [abs_of_neg h] at h1 h2
    right
    exact ⟨b + x, ⟨by linarith, by linarith⟩, hα'⟩

theorem sum_inv_succ_sq_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have key : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) - 1 / ((n : ℝ) + 1) ^ 2 =
        n / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + 1)) := by
      field_simp; ring
    have hpos : 0 ≤ (n : ℝ) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + 1)) := by positivity
    push_cast
    linarith

/-- `∫ |K(α − β)| dσ(α) ≤ (10L² + 2M²) m` if every arc of length `1/M` has mass `≤ m`. -/
theorem integral_abs_fejerKernel_le {σ : Measure Circle1} [IsFiniteMeasure σ] {M m : ℝ}
    (hM : 1 ≤ M) (hm : 0 ≤ m) (harc : ∀ x : ℝ, σ (arc x (1 / M)) ≤ ENNReal.ofReal m)
    (L : ℕ) (β : Circle1) :
    ∫ α, |fejerKernel L (α - β)| ∂σ ≤ (10 * (L : ℝ) ^ 2 + 2 * M ^ 2) * m := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective β
  have hM0 : 0 < M := by linarith
  set J := ⌊M / 2⌋₊ + 1 with hJ
  set c : ℕ → ℝ := fun j => if j = 0 then 5 * (L : ℝ) ^ 2 else M ^ 2 / (2 * (j : ℝ) ^ 2) with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    simp only [hc]; split_ifs <;> positivity
  have hshell : ∀ j, σ.real (shell M (b : Circle1) j) ≤ 2 * m := by
    intro j
    have h1 : σ (shell M (b : Circle1) j) ≤ ENNReal.ofReal m + ENNReal.ofReal m :=
      (measure_mono (shell_subset hM0 b j)).trans
        ((measure_union_le _ _).trans (add_le_add (harc _) (harc _)))
    rw [measureReal_def]
    calc (σ (shell M (b : Circle1) j)).toReal
        ≤ (ENNReal.ofReal m + ENNReal.ofReal m).toReal :=
          ENNReal.toReal_mono (by simp) h1
      _ = 2 * m := by
          rw [← ENNReal.ofReal_add hm hm, ENNReal.toReal_ofReal (by linarith)]; ring
  have hpt : ∀ α : Circle1, |fejerKernel L (α - b)| ≤
      ∑ j ∈ Finset.range J, c j * (shell M (b : Circle1) j).indicator 1 α := by
    intro α
    set r := ‖α - (b : Circle1)‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr2 : r ≤ 1 / 2 := by
      have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := α - (b : Circle1)) one_ne_zero
      simpa using this
    set j₀ := ⌊M * r⌋₊ with hj₀
    have hj₀J : j₀ ∈ Finset.range J := by
      rw [Finset.mem_range, hJ, Nat.lt_add_one_iff]
      exact Nat.floor_le_floor (by nlinarith)
    have hmem : α ∈ shell M (b : Circle1) j₀ := by
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hM0, mul_comm]
        exact Nat.floor_le (by positivity)
      · rw [lt_div_iff₀ hM0, mul_comm]
        exact Nat.lt_floor_add_one _
    have hK : |fejerKernel L (α - b)| ≤ c j₀ := by
      by_cases hj : j₀ = 0
      · simp only [hc, hj, if_true]
        exact abs_fejerKernel_le_sq L _
      · simp only [hc, hj, if_false]
        have hj1 : (1 : ℝ) ≤ j₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
        have hrj : (j₀ : ℝ) / M ≤ r := hmem.1
        have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hrj
        have hb := abs_fejerKernel_mul_le L (α - (b : Circle1))
        rw [← hr] at hb
        rw [le_div_iff₀ (by positivity)]
        have hsq : (j₀ : ℝ) ^ 2 ≤ M ^ 2 * r ^ 2 := by
          have : (j₀ : ℝ) ≤ M * r := by rwa [div_le_iff₀ hM0, mul_comm] at hrj
          nlinarith
        have hK0 := abs_nonneg (fejerKernel L (α - b))
        nlinarith
    calc |fejerKernel L (α - b)| ≤ c j₀ := hK
      _ = c j₀ * (shell M (b : Circle1) j₀).indicator 1 α := by
          rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      _ ≤ ∑ j ∈ Finset.range J, c j * (shell M (b : Circle1) j).indicator 1 α :=
          Finset.single_le_sum (f := fun j => c j * (shell M (b : Circle1) j).indicator 1 α)
            (fun j _ => mul_nonneg (hc0 j) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
            hj₀J
  have hintK : Integrable (fun α => |fejerKernel L (α - b)|) σ :=
    ((continuous_fejerKernel L).comp (continuous_id.sub continuous_const)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintS : ∀ j, Integrable (fun α => c j * (shell M (b : Circle1) j).indicator 1 α) σ :=
    fun j => ((integrable_const (1 : ℝ)).indicator (measurableSet_shell M _ j)).const_mul _
  have hsumc : ∑ j ∈ Finset.range J, c j ≤ 5 * (L : ℝ) ^ 2 + M ^ 2 := by
    rw [hJ, Finset.sum_range_succ']
    simp only [hc, if_true, Nat.succ_ne_zero, if_false]
    have h1 : ∑ i ∈ Finset.range ⌊M / 2⌋₊, M ^ 2 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2) =
        M ^ 2 / 2 * ∑ i ∈ Finset.range ⌊M / 2⌋₊, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; field_simp
    have h2 := sum_inv_succ_sq_le ⌊M / 2⌋₊
    have h3 : (0 : ℝ) ≤ 2 / ((⌊M / 2⌋₊ : ℝ) + 1) := by positivity
    rw [h1]
    nlinarith [sq_nonneg M]
  calc ∫ α, |fejerKernel L (α - b)| ∂σ
      ≤ ∫ α, ∑ j ∈ Finset.range J, c j * (shell M (b : Circle1) j).indicator 1 α ∂σ :=
        integral_mono hintK (integrable_finsetSum _ fun j _ => hintS j) hpt
    _ = ∑ j ∈ Finset.range J, c j * σ.real (shell M (b : Circle1) j) := by
        rw [integral_finsetSum _ fun j _ => hintS j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_indicator_one (measurableSet_shell M _ j)]
    _ ≤ ∑ j ∈ Finset.range J, c j * (2 * m) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hshell j) (hc0 j)
    _ = (∑ j ∈ Finset.range J, c j) * (2 * m) := by rw [Finset.sum_mul]
    _ ≤ (5 * (L : ℝ) ^ 2 + M ^ 2) * (2 * m) := mul_le_mul_of_nonneg_right hsumc (by positivity)
    _ = (10 * (L : ℝ) ^ 2 + 2 * M ^ 2) * m := by ring

/-! ### The transfer -/

/-- `∫ P dσ ≤ (10L + 2M) m ∫ P` for a real trigonometric polynomial `P ≥ 0` of degree at
most `L`, if `M ≤ L` and every arc of length `1/M` has `σ`-mass at most `m`. -/
theorem integral_le_of_arcMass {σ : Measure Circle1} [IsFiniteMeasure σ] {M m : ℝ}
    (hM : 1 ≤ M) (hm : 0 ≤ m) (harc : ∀ x : ℝ, σ (arc x (1 / M)) ≤ ENNReal.ofReal m)
    {L : ℕ} (hML : M ≤ L) {S : Finset ℤ} (hS : S ⊆ Finset.Icc (-(L : ℤ)) L) (b : ℤ → ℂ)
    {P : Circle1 → ℝ} (hP0 : ∀ t, 0 ≤ P t) (hP : ∀ t, (P t : ℂ) = trigPoly S b t) :
    ∫ t, P t ∂σ ≤ (10 * L + 2 * M) * m * ∫ t, P t ∂haarT := by
  have hL : (0 : ℝ) < L := by linarith
  have hPeq : P = fun t => (trigPoly S b t).re := funext fun t => by rw [← hP]; simp
  have hPc : Continuous P := by rw [hPeq]; exact Complex.continuous_re.comp (continuous_trigPoly S b)
  have hrep : ∀ α, (L : ℝ) * P α = ∫ β, P β * fejerKernel L (α - β) ∂haarT := by
    intro α
    have h := reproduce_trigPoly hS b α
    rw [← hP α] at h
    simp_rw [← hP, ← Complex.ofReal_mul] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hKc : Continuous fun p : Circle1 × Circle1 => fejerKernel L (p.1 - p.2) :=
    (continuous_fejerKernel L).comp (continuous_fst.sub continuous_snd)
  have hF : Integrable (Function.uncurry fun α β => P β * |fejerKernel L (α - β)|)
      (σ.prod haarT) :=
    ((hPc.comp continuous_snd).mul hKc.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set C := (10 * (L : ℝ) ^ 2 + 2 * M ^ 2) * m with hC
  have hP1 : 0 ≤ ∫ t, P t ∂haarT := integral_nonneg hP0
  have hmain : (L : ℝ) * ∫ t, P t ∂σ ≤ C * ∫ t, P t ∂haarT := by
    calc (L : ℝ) * ∫ t, P t ∂σ = ∫ α, (L : ℝ) * P α ∂σ := (integral_const_mul _ _).symm
      _ = ∫ α, ∫ β, P β * fejerKernel L (α - β) ∂haarT ∂σ := by simp_rw [hrep]
      _ ≤ ∫ α, ∫ β, P β * |fejerKernel L (α - β)| ∂haarT ∂σ := by
          refine integral_mono ?_ hF.integral_prod_left fun α => ?_
          · simp_rw [← hrep]
            exact (continuous_const.mul hPc).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · refine integral_mono ?_ ?_ fun β => ?_
            · exact (hPc.mul ((continuous_fejerKernel L).comp
                (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            · exact (hPc.mul ((continuous_fejerKernel L).comp
                (continuous_const.sub continuous_id)).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            · exact mul_le_mul_of_nonneg_left (le_abs_self _) (hP0 β)
      _ = ∫ β, ∫ α, P β * |fejerKernel L (α - β)| ∂σ ∂haarT := integral_integral_swap hF
      _ = ∫ β, P β * ∫ α, |fejerKernel L (α - β)| ∂σ ∂haarT := by
          simp_rw [integral_const_mul]
      _ ≤ ∫ β, P β * C ∂haarT := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun β => ?_) ?_
            (Eventually.of_forall fun β => ?_)
          · exact mul_nonneg (hP0 β) (integral_nonneg fun α => abs_nonneg _)
          · exact (hPc.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact mul_le_mul_of_nonneg_left (integral_abs_fejerKernel_le hM hm harc L β) (hP0 β)
      _ = C * ∫ t, P t ∂haarT := by rw [integral_mul_const]; ring
  have hC' : C ≤ (10 * L + 2 * M) * m * L := by
    rw [hC]
    have : M ^ 2 ≤ M * L := by nlinarith
    nlinarith
  have h2 : (L : ℝ) * ∫ t, P t ∂σ ≤ (L : ℝ) * ((10 * L + 2 * M) * m * ∫ t, P t ∂haarT) := by
    calc (L : ℝ) * ∫ t, P t ∂σ ≤ C * ∫ t, P t ∂haarT := hmain
      _ ≤ (10 * L + 2 * M) * m * L * ∫ t, P t ∂haarT := mul_le_mul_of_nonneg_right hC' hP1
      _ = (L : ℝ) * ((10 * L + 2 * M) * m * ∫ t, P t ∂haarT) := by ring
  exact le_of_mul_le_mul_left h2 hL

end

end GelfondSarnak.Morphic
