import GelfondSarnak.LocalLaws.Statements
import GelfondSarnak.Morphic.FejerTransfer
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The product Fejér kernel on `𝕋^d`

Paper, proof of Lemma `a:readout-smoothing`
(`appendices/tools.tex`): facts about the product Fejér kernel `∏_i F_K(x_i)`,
`F_K(t) = K^{−1}|∑_{j<K} e(jt)|²`:

* `fejerKernel1_expand`: `F_K(t) = ∑_{|h| ≤ K} (1 − |h|/K)_+ e(ht)`;
* `fejerKernelProd_expand`: `∏_iF_K(z_i) = ∑_{‖k‖_∞ ≤ K} w_K(k) e(k·z)`;
* `fejerSmooth_expand`: `f_K = ∑_{‖k‖_∞≤K} w_K(k) f̂(k) e(k·x)`;
* `integral_fejerKernelProd_sub`: `∫ ∏_iF_K(x_i − y_i) dy = 1`;
* `integral_fejerKernelProd_tail_le`: the kernel mass outside the `δ`-box is at most
  `d/(4Kδ²)` ("The product kernel has mass `O_d((Kδ)^{−1})` outside the `δ`-box"; the
  cruder bound `d/(4Kδ²)` suffices with `δ = K^{−1/8}`).

The one-dimensional tools (`dirichletSum`, `normSq_dirichletSum`, `sum_diff_eq`,
`norm_dirichletSum_mul_le`, `integral_fourier_haar`, `fourier_sub_apply`) come from
`GelfondSarnak.Morphic.FejerTransfer`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory UnitAddTorus
open scoped BigOperators

/-! ### The measures -/

theorem volume_unitAddCircle_eq :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

theorem volume_unitAddTorus_eq {ι : Type} [Fintype ι] :
    (volume : Measure (UnitAddTorus ι)) = Measure.pi fun _ => AddCircle.haarAddCircle := by
  rw [volume_pi]
  congr 1
  funext _
  exact volume_unitAddCircle_eq

theorem isProbabilityMeasure_volume_circle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [volume_unitAddCircle_eq]; infer_instance

theorem isProbabilityMeasure_volume_torus {ι : Type} [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  rw [volume_unitAddTorus_eq]; infer_instance

attribute [local instance] isProbabilityMeasure_volume_circle isProbabilityMeasure_volume_torus

theorem mFourierCoeff_eq_integral_volume {ι : Type} [Fintype ι] (f : UnitAddTorus ι → ℂ)
    (n : ι → ℤ) : mFourierCoeff f n = ∫ t, mFourier (-n) t * f t := by
  rw [volume_unitAddTorus_eq]; rfl

theorem mFourier_apply' {ι : Type} [Fintype ι] (n : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier n x = ∏ i, fourier (n i) (x i) := rfl

theorem integral_fourier_volume (n : ℤ) :
    ∫ t : UnitAddCircle, fourier n t = if n = 0 then 1 else 0 := by
  rw [volume_unitAddCircle_eq]; exact GelfondSarnak.Morphic.integral_fourier_haar n

theorem integral_mFourier_volume {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℤ) :
    ∫ t : UnitAddTorus ι, mFourier n t = if n = 0 then 1 else 0 := by
  rw [volume_unitAddTorus_eq]
  simp_rw [mFourier_apply']
  rw [integral_fintype_prod_eq_prod (f := fun i (t : UnitAddCircle) => fourier (n i) t)]
  simp_rw [← volume_unitAddCircle_eq, integral_fourier_volume]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hi' : n i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi'])

theorem mFourier_sub_apply {ι : Type} [Fintype ι] (k : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier k (x - y) = mFourier k x * mFourier (-k) y := by
  simp only [mFourier_apply', ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact GelfondSarnak.Morphic.fourier_sub_apply (k i) (x i) (y i)

theorem continuous_fourier_apply (n : ℤ) : Continuous fun t : UnitAddCircle => fourier n t :=
  (fourier n).continuous

/-! ### The one-dimensional kernel -/

theorem fejerKernel1_eq (K : ℕ) (t : UnitAddCircle) :
    fejerKernel1 K t = (K : ℝ)⁻¹ * ‖GelfondSarnak.Morphic.dirichletSum K t‖ ^ 2 := rfl

theorem fejerKernel1_nonneg (K : ℕ) (t : UnitAddCircle) : 0 ≤ fejerKernel1 K t := by
  unfold fejerKernel1; positivity

theorem continuous_fejerKernel1 (K : ℕ) : Continuous (fejerKernel1 K) := by
  have : fejerKernel1 K = fun t => (K : ℝ)⁻¹ * ‖GelfondSarnak.Morphic.dirichletSum K t‖ ^ 2 :=
    rfl
  rw [this]
  exact continuous_const.mul ((GelfondSarnak.Morphic.continuous_dirichletSum K).norm.pow 2)

/-- The one-dimensional Fejér weight `(1 − |h|/K)_+`. -/
def fejerWeight1 (K : ℕ) (h : ℤ) : ℝ := max 0 (1 - |(h : ℝ)| / K)

theorem fejerWeight1_nonneg (K : ℕ) (h : ℤ) : 0 ≤ fejerWeight1 K h := le_max_left _ _

theorem fejerWeight1_le_one {K : ℕ} (h : ℤ) : fejerWeight1 K h ≤ 1 := by
  unfold fejerWeight1
  apply max_le zero_le_one
  have : 0 ≤ |(h : ℝ)| / K := by positivity
  linarith

theorem fejerWeight1_zero {K : ℕ} : fejerWeight1 K 0 = 1 := by
  simp [fejerWeight1]

theorem fejerWeight_eq_prod {ι : Type} [Fintype ι] (K : ℕ) (k : ι → ℤ) :
    fejerWeight K k = ∏ i, fejerWeight1 K (k i) := rfl

theorem toNat_div_eq_fejerWeight1 {K : ℕ} (hK : 1 ≤ K) (m : ℤ) :
    (((((K : ℤ) - |m|).toNat : ℕ) : ℝ)) / K = fejerWeight1 K m := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  unfold fejerWeight1
  rcases le_or_gt |m| K with h | h
  · have h1 : ((((K : ℤ) - |m|).toNat : ℕ) : ℝ) = (K : ℝ) - |(m : ℝ)| := by
      have : (((K : ℤ) - |m|).toNat : ℤ) = (K : ℤ) - |m| := Int.toNat_of_nonneg (by omega)
      have h2 : ((((K : ℤ) - |m|).toNat : ℕ) : ℝ) = ((((K : ℤ) - |m|).toNat : ℤ) : ℝ) := by
        push_cast; rfl
      rw [h2, this]; push_cast; rfl
    rw [h1]
    have : |(m : ℝ)| ≤ K := by exact_mod_cast h
    rw [max_eq_right (by rw [sub_nonneg, div_le_one hK0]; exact this)]
    field_simp
  · have h1 : ((K : ℤ) - |m|).toNat = 0 := by omega
    rw [h1]
    have : (K : ℝ) < |(m : ℝ)| := by exact_mod_cast h
    rw [max_eq_left (by rw [sub_nonpos, le_div_iff₀ hK0]; linarith)]
    simp

/-- `F_K(t) = ∑_{|h| ≤ K} (1 − |h|/K)_+ e(ht)`. -/
theorem fejerKernel1_expand {K : ℕ} (hK : 1 ≤ K) (t : UnitAddCircle) :
    ((fejerKernel1 K t : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(K : ℤ)) K, ((fejerWeight1 K h : ℝ) : ℂ) * fourier h t := by
  rw [fejerKernel1_eq, Complex.ofReal_mul, GelfondSarnak.Morphic.normSq_dirichletSum]
  set g : ℤ → ℂ := fun m => if m ∈ Finset.Icc (-(K : ℤ)) K then fourier m t else 0 with hg
  have hgs : ∀ m, m ∉ Finset.Icc (-(K : ℤ)) K → g m = 0 := fun m hm => by
    simp only [hg]; rw [if_neg hm]
  have hsum : ∑ j ∈ Finset.range K, ∑ j' ∈ Finset.range K, fourier ((j : ℤ) - j') t =
      ∑ j ∈ Finset.range K, ∑ j' ∈ Finset.range K, g ((j : ℤ) - j') := by
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun j' hj' => ?_
    have hj1 := Finset.mem_range.1 hj
    have hj2 := Finset.mem_range.1 hj'
    simp only [hg]
    rw [if_pos (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
  rw [hsum, GelfondSarnak.Morphic.sum_diff_eq K K g hgs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [hg]
  rw [if_pos hm, ← toNat_div_eq_fejerWeight1 hK m]
  push_cast
  ring

/-- `F_K(t)·16‖t‖² ≤ 4/K`, i.e. `F_K(t) ≤ 1/(4K‖t‖²)`. -/
theorem fejerKernel1_mul_sq_le {K : ℕ} (hK : 1 ≤ K) (t : UnitAddCircle) :
    fejerKernel1 K t * (16 * ‖t‖ ^ 2) ≤ 4 / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := GelfondSarnak.Morphic.norm_dirichletSum_mul_le K t
  have h0 : 0 ≤ ‖GelfondSarnak.Morphic.dirichletSum K t‖ * (4 * ‖t‖) := by positivity
  have hsq : (‖GelfondSarnak.Morphic.dirichletSum K t‖ * (4 * ‖t‖)) ^ 2 ≤ 4 := by
    nlinarith
  rw [fejerKernel1_eq]
  rw [le_div_iff₀ hK0]
  have : (K : ℝ)⁻¹ * ‖GelfondSarnak.Morphic.dirichletSum K t‖ ^ 2 * (16 * ‖t‖ ^ 2) * K =
      (‖GelfondSarnak.Morphic.dirichletSum K t‖ * (4 * ‖t‖)) ^ 2 := by
    field_simp; ring
  rw [this]; exact hsq

/-- Off the `δ`-arc, `F_K ≤ 1/(4Kδ²)`. -/
theorem fejerKernel1_le_of_le_norm {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {t : UnitAddCircle} (ht : δ ≤ ‖t‖) : fejerKernel1 K t ≤ 1 / (4 * K * δ ^ 2) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := fejerKernel1_mul_sq_le hK t
  have hF := fejerKernel1_nonneg K t
  have hsq : δ ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ hδ.le ht 2
  have h2 : fejerKernel1 K t * (16 * δ ^ 2) ≤ 4 / K :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hF) h
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hK0] at h2
  nlinarith

/-- `∫ F_K(x − t) dt = 1`. -/
theorem integral_fejerKernel1_sub {K : ℕ} (hK : 1 ≤ K) (x : UnitAddCircle) :
    ∫ t : UnitAddCircle, fejerKernel1 K (x - t) = 1 := by
  have hC : ∫ t : UnitAddCircle, ((fejerKernel1 K (x - t) : ℝ) : ℂ) = 1 := by
    simp_rw [fejerKernel1_expand hK, GelfondSarnak.Morphic.fourier_sub_apply]
    rw [integral_finsetSum]
    · have : ∀ h ∈ Finset.Icc (-(K : ℤ)) K,
          ∫ t : UnitAddCircle, ((fejerWeight1 K h : ℝ) : ℂ) * (fourier h x * fourier (-h) t) =
            if h = 0 then 1 else 0 := by
        intro h _
        rw [integral_const_mul, integral_const_mul, integral_fourier_volume]
        by_cases h0 : h = 0
        · subst h0; simp [fejerWeight1_zero]
        · have : -h ≠ 0 := neg_ne_zero.2 h0
          simp [h0, this]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
    · intro h _
      exact ((continuous_const.mul (continuous_const.mul
        (continuous_fourier_apply _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [integral_complex_ofReal] at hC
  exact_mod_cast hC

/-! ### The product kernel -/

theorem fejerKernelProd_nonneg {ι : Type} [Fintype ι] (K : ℕ) (z : UnitAddTorus ι) :
    0 ≤ fejerKernelProd K z :=
  Finset.prod_nonneg fun i _ => fejerKernel1_nonneg K (z i)

theorem continuous_fejerKernelProd {ι : Type} [Fintype ι] (K : ℕ) :
    Continuous (fejerKernelProd (ι := ι) K) :=
  continuous_finset_prod _ fun i _ => (continuous_fejerKernel1 K).comp (continuous_apply i)

theorem fejerWeight_nonneg {ι : Type} [Fintype ι] (K : ℕ) (k : ι → ℤ) :
    0 ≤ fejerWeight K k := Finset.prod_nonneg fun i _ => fejerWeight1_nonneg K (k i)

theorem fejerWeight_le_one {ι : Type} [Fintype ι] (K : ℕ) (k : ι → ℤ) :
    fejerWeight K k ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => fejerWeight1_nonneg K (k i))
    (fun i _ => fejerWeight1_le_one (k i))

theorem fejerWeight_zero {ι : Type} [Fintype ι] (K : ℕ) : fejerWeight K (0 : ι → ℤ) = 1 := by
  rw [fejerWeight_eq_prod]
  exact Finset.prod_eq_one fun i _ => fejerWeight1_zero

theorem zero_mem_torusBox {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) :
    (0 : ι → ℤ) ∈ torusBox K := by
  unfold torusBox
  rw [Fintype.mem_piFinset]
  intro i
  simp

theorem card_torusBox {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) :
    ((torusBox (ι := ι) K).card : ℝ) = (2 * (K : ℝ) + 1) ^ Fintype.card ι := by
  unfold torusBox
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  push_cast
  congr 1
  have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [this]; push_cast; ring

/-- `∏_iF_K(z_i) = ∑_{‖k‖_∞ ≤ K} w_K(k) e(k·z)`. -/
theorem fejerKernelProd_expand {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 1 ≤ K)
    (z : UnitAddTorus ι) :
    ((fejerKernelProd K z : ℝ) : ℂ) =
      ∑ k ∈ torusBox K, ((fejerWeight K k : ℝ) : ℂ) * mFourier k z := by
  unfold fejerKernelProd
  push_cast
  simp_rw [fejerKernel1_expand hK]
  rw [Finset.prod_univ_sum]
  unfold torusBox
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, mFourier_apply', fejerWeight_eq_prod]
  push_cast
  rfl

/-- `∫ ∏_iF_K(x_i − y_i) dy = 1`. -/
theorem integral_fejerKernelProd_sub {ι : Type} [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (x : UnitAddTorus ι) :
    ∫ y : UnitAddTorus ι, fejerKernelProd K (x - y) = 1 := by
  rw [volume_unitAddTorus_eq]
  unfold fejerKernelProd
  simp only [Pi.sub_apply]
  rw [integral_fintype_prod_eq_prod (f := fun i (t : UnitAddCircle) => fejerKernel1 K (x i - t))]
  simp_rw [← volume_unitAddCircle_eq, integral_fejerKernel1_sub hK]
  simp

theorem measurable_fejerKernelProd_sub {ι : Type} [Fintype ι] (K : ℕ) (x : UnitAddTorus ι) :
    Measurable fun y : UnitAddTorus ι => fejerKernelProd K (x - y) :=
  ((continuous_fejerKernelProd K).comp (continuous_const.sub continuous_id)).measurable

theorem integrable_fejerKernelProd_sub {ι : Type} [Fintype ι] (K : ℕ) (x : UnitAddTorus ι) :
    Integrable fun y : UnitAddTorus ι => fejerKernelProd K (x - y) :=
  ((continuous_fejerKernelProd K).comp (continuous_const.sub continuous_id))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The kernel tail: `∫ ∏_iF_K(x_i − y_i)·1_{‖x−y‖ ≥ δ} dy ≤ d/(4Kδ²)`. -/
theorem integral_fejerKernelProd_tail_le {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) (x : UnitAddTorus ι) :
    ∫ y : UnitAddTorus ι, fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0) ≤
      Fintype.card ι / (4 * K * δ ^ 2) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  -- the coordinate tails
  set G : ι → ι → UnitAddCircle → ℝ := fun i j t =>
    fejerKernel1 K (x j - t) * (if j = i then (if δ ≤ ‖x j - t‖ then 1 else 0) else 1) with hG
  have hGmeas : ∀ i j, Measurable (G i j) := by
    intro i j
    refine ((continuous_fejerKernel1 K).comp (continuous_const.sub continuous_id)).measurable.mul
      ?_
    split_ifs
    · exact Measurable.ite (measurableSet_le measurable_const
        ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable))
        measurable_const measurable_const
    · exact measurable_const
  have hGint : ∀ i j, Integrable (G i j) := by
    intro i j
    refine Integrable.mono' (integrable_const (K : ℝ)) (hGmeas i j).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    have hF := fejerKernel1_nonneg K (x j - t)
    have hFle : fejerKernel1 K (x j - t) ≤ K := by
      rw [fejerKernel1_eq]
      have := GelfondSarnak.Morphic.norm_dirichletSum_le_card K (x j - t)
      have h2 : ‖GelfondSarnak.Morphic.dirichletSum K (x j - t)‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
      calc (K : ℝ)⁻¹ * ‖GelfondSarnak.Morphic.dirichletSum K (x j - t)‖ ^ 2
          ≤ (K : ℝ)⁻¹ * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K := by field_simp
    simp only [hG, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_nonneg hF, hFle]
  have hGi : ∀ i, ∫ t : UnitAddCircle, G i i t ≤ 1 / (4 * K * δ ^ 2) := by
    intro i
    calc ∫ t : UnitAddCircle, G i i t ≤ ∫ _ : UnitAddCircle, 1 / (4 * K * δ ^ 2) := by
          refine integral_mono (hGint i i) (integrable_const _) fun t => ?_
          simp only [hG, if_true]
          split_ifs with h
          · rw [mul_one]; exact fejerKernel1_le_of_le_norm hK hδ h
          · rw [mul_zero]; positivity
      _ = 1 / (4 * K * δ ^ 2) := by simp
  have hGj : ∀ i j, j ≠ i → ∫ t : UnitAddCircle, G i j t = 1 := by
    intro i j hji
    simp only [hG, if_neg hji, mul_one]
    exact integral_fejerKernel1_sub hK (x j)
  have hprod : ∀ i, ∫ y : UnitAddTorus ι, fejerKernelProd K (x - y) *
      (if δ ≤ ‖x i - y i‖ then 1 else 0) ≤ 1 / (4 * K * δ ^ 2) := by
    intro i
    have hpt : ∀ y : UnitAddTorus ι, fejerKernelProd K (x - y) *
        (if δ ≤ ‖x i - y i‖ then 1 else 0) = ∏ j, G i j (y j) := by
      intro y
      simp only [hG, Finset.prod_mul_distrib, fejerKernelProd, Pi.sub_apply]
      congr 1
      rw [Finset.prod_ite_eq' Finset.univ i (fun j => if δ ≤ ‖x j - y j‖ then (1 : ℝ) else 0)]
      simp
    simp_rw [hpt]
    rw [volume_unitAddTorus_eq, integral_fintype_prod_eq_prod (f := G i)]
    simp_rw [← volume_unitAddCircle_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have : ∏ j ∈ Finset.univ.erase i, ∫ t : UnitAddCircle, G i j t = 1 :=
      Finset.prod_eq_one fun j hj => hGj i j (Finset.ne_of_mem_erase hj)
    rw [this, mul_one]
    exact hGi i
  -- the union bound
  have hunion : ∀ y : UnitAddTorus ι, fejerKernelProd K (x - y) *
      (if δ ≤ ‖x - y‖ then 1 else 0) ≤
      ∑ i, fejerKernelProd K (x - y) * (if δ ≤ ‖x i - y i‖ then 1 else 0) := by
    intro y
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (fejerKernelProd_nonneg K _)
    split_ifs with h
    · obtain ⟨i, hi⟩ : ∃ i, δ ≤ ‖x i - y i‖ := by
        by_contra hne
        push Not at hne
        have : ‖x - y‖ < δ := (pi_norm_lt_iff hδ).2 fun i => by
          simpa using hne i
        linarith
      calc (1 : ℝ) = if δ ≤ ‖x i - y i‖ then 1 else 0 := by rw [if_pos hi]
        _ ≤ ∑ j, (if δ ≤ ‖x j - y j‖ then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun j => if δ ≤ ‖x j - y j‖ then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hintI : ∀ i, Integrable fun y : UnitAddTorus ι => fejerKernelProd K (x - y) *
      (if δ ≤ ‖x i - y i‖ then 1 else 0) := by
    intro i
    refine (integrable_fejerKernelProd_sub K x).mul_bdd ?_ (c := 1) (ae_of_all _ fun y => ?_)
    · exact (Measurable.ite (measurableSet_le measurable_const
        ((continuous_norm.comp (continuous_const.sub (continuous_apply i))).measurable))
        measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hint0 : Integrable fun y : UnitAddTorus ι => fejerKernelProd K (x - y) *
      (if δ ≤ ‖x - y‖ then 1 else 0) := by
    refine (integrable_fejerKernelProd_sub K x).mul_bdd ?_ (c := 1) (ae_of_all _ fun y => ?_)
    · exact (Measurable.ite (measurableSet_le measurable_const
        ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable))
        measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  calc ∫ y : UnitAddTorus ι, fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0)
      ≤ ∫ y : UnitAddTorus ι, ∑ i, fejerKernelProd K (x - y) *
          (if δ ≤ ‖x i - y i‖ then 1 else 0) :=
        integral_mono hint0 (integrable_finsetSum _ fun i _ => hintI i) hunion
    _ = ∑ i, ∫ y : UnitAddTorus ι, fejerKernelProd K (x - y) *
          (if δ ≤ ‖x i - y i‖ then 1 else 0) := integral_finsetSum _ fun i _ => hintI i
    _ ≤ ∑ _i : ι, 1 / (4 * K * δ ^ 2) := Finset.sum_le_sum fun i _ => hprod i
    _ = Fintype.card ι / (4 * K * δ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end GelfondSarnak.LocalLaws
