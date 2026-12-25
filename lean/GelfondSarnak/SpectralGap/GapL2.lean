import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import GelfondSarnak.SpectralGap.GapMulti

/-!
# Kernel operators on scalar `ℓ²` spaces

Paper: e:transfer and e:gram. All operators of the periodic test are given by explicit
kernels on countable index sets. The Schur test gives a bounded operator with an exact
coordinate formula. Tensor products of square-summable vectors and the monomial vectors of
points of the open unit polydisc are the remaining building blocks.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ENNReal

/-- Scalar `ℓ²` over an index type. -/
abbrev GapL2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

section Basic

variable {ι : Type*}

theorem gapL2_summable_sq (f : GapL2 ι) : Summable fun i => ‖f i‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).1 (lp.memℓp f)
  simpa using h

theorem gapL2_norm_sq (f : GapL2 ι) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) f
  simpa using h

theorem gapL2_hasSum_sq (f : GapL2 ι) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  rw [gapL2_norm_sq]; exact (gapL2_summable_sq f).hasSum

theorem gapL2_norm_apply_le (f : GapL2 ι) (i : ι) : ‖f i‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by norm_num) f i

/-- An element of `ℓ²` from a square-summable family. -/
def gapL2mk (f : ι → ℂ) (h : Summable fun i => ‖f i‖ ^ 2) : GapL2 ι :=
  ⟨f, memℓp_gen (by simpa using h)⟩

@[simp] theorem gapL2mk_apply (f : ι → ℂ) (h : Summable fun i => ‖f i‖ ^ 2) (i : ι) :
    gapL2mk f h i = f i := rfl

theorem gapL2_norm_le_of {f : GapL2 ι} {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' i, ‖f i‖ ^ 2 ≤ C ^ 2) : ‖f‖ ≤ C := by
  have := gapL2_norm_sq f
  nlinarith [norm_nonneg f]

theorem gapL2_ext {f g : GapL2 ι} (h : ∀ i, f i = g i) : f = g := lp.ext (funext h)

/-- Cauchy–Schwarz for nonnegative series in the form `r² ≤ f g`. -/
theorem gap_tsum_sq_le {κ : Type*} (r f g : κ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ht : ∀ i, r i ^ 2 ≤ f i * g i) (hr : Summable r) (hfs : Summable f) (hgs : Summable g) :
    (∑' i, r i) ^ 2 ≤ (∑' i, f i) * ∑' i, g i := by
  have hR : Filter.Tendsto (fun s : Finset κ => (∑ i ∈ s, r i) ^ 2) Filter.atTop
      (nhds ((∑' i, r i) ^ 2)) := hr.hasSum.pow 2
  have hFG : Filter.Tendsto (fun s : Finset κ => (∑ i ∈ s, f i) * ∑ i ∈ s, g i)
      Filter.atTop (nhds ((∑' i, f i) * ∑' i, g i)) := Filter.Tendsto.mul hfs.hasSum hgs.hasSum
  exact le_of_tendsto_of_tendsto' hR hFG fun s =>
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => hf i) (fun i _ => hg i)
      (fun i _ => ht i)

end Basic

section Schur

variable {ι ι' : Type*}

/-- Hypotheses of the Schur test with constant `A`. -/
structure GapSchur (m : ι → ι' → ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  row_summable : ∀ i, Summable fun j => ‖m i j‖
  row_le : ∀ i, ∑' j, ‖m i j‖ ≤ A
  col_summable : ∀ j, Summable fun i => ‖m i j‖
  col_le : ∀ j, ∑' i, ‖m i j‖ ≤ A

variable {m : ι → ι' → ℂ} {A : ℝ}

theorem GapSchur.summable_apply (h : GapSchur m A) (g : GapL2 ι') (i : ι) :
    Summable fun j => m i j * g j := by
  refine Summable.of_norm_bounded ((h.row_summable i).mul_right ‖g‖) fun j => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (gapL2_norm_apply_le g j) (norm_nonneg _)

private theorem GapSchur.row_sq_le (h : GapSchur m A) (g : GapL2 ι') (i : ι) :
    ‖∑' j, m i j * g j‖ ^ 2 ≤ A * ∑' j, ‖m i j‖ * ‖g j‖ ^ 2 := by
  have hs2 : Summable fun j => ‖m i j‖ * ‖g j‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun j => by positivity)
      (fun j => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (gapL2_norm_apply_le g j) 2) (norm_nonneg _))
      ((h.row_summable i).mul_right (‖g‖ ^ 2))
  have hs1 : Summable fun j => ‖m i j‖ * ‖g j‖ := by
    simpa [norm_mul] using (h.summable_apply g i).norm
  have h1 : ‖∑' j, m i j * g j‖ ≤ ∑' j, ‖m i j‖ * ‖g j‖ := by
    simpa [norm_mul] using norm_tsum_le_tsum_norm (h.summable_apply g i).norm
  have h2 := gap_tsum_sq_le (fun j => ‖m i j‖ * ‖g j‖) (fun j => ‖m i j‖)
    (fun j => ‖m i j‖ * ‖g j‖ ^ 2) (fun j => norm_nonneg _) (fun j => by positivity)
    (fun j => by ring_nf; exact le_refl _) hs1 (h.row_summable i) hs2
  have h3 : 0 ≤ ∑' j, ‖m i j‖ * ‖g j‖ ^ 2 := tsum_nonneg fun j => by positivity
  calc ‖∑' j, m i j * g j‖ ^ 2 ≤ (∑' j, ‖m i j‖ * ‖g j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ A * ∑' j, ‖m i j‖ * ‖g j‖ ^ 2 := mul_le_mul_of_nonneg_right (h.row_le i) h3

private theorem GapSchur.sum_le (h : GapSchur m A) (g : GapL2 ι') (s : Finset ι) :
    ∑ i ∈ s, ‖∑' j, m i j * g j‖ ^ 2 ≤ A ^ 2 * ‖g‖ ^ 2 := by
  have hs2 : ∀ i, Summable fun j => ‖m i j‖ * ‖g j‖ ^ 2 := fun i =>
    Summable.of_nonneg_of_le (fun j => by positivity)
      (fun j => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (gapL2_norm_apply_le g j) 2) (norm_nonneg _))
      ((h.row_summable i).mul_right (‖g‖ ^ 2))
  calc ∑ i ∈ s, ‖∑' j, m i j * g j‖ ^ 2
      ≤ ∑ i ∈ s, A * ∑' j, ‖m i j‖ * ‖g j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h.row_sq_le g i
    _ = A * ∑' j, (∑ i ∈ s, ‖m i j‖) * ‖g j‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun i _ => hs2 i)]
        simp_rw [Finset.sum_mul]
    _ ≤ A * ∑' j, A * ‖g j‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ h.nonneg
        apply Summable.tsum_le_tsum _
          ((summable_sum (s := s) fun i _ => hs2 i).congr fun j => by simp [Finset.sum_mul])
          ((gapL2_summable_sq g).mul_left A)
        intro j
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Summable.sum_le_tsum s (fun i _ => norm_nonneg _) (h.col_summable j)).trans
          (h.col_le j)
    _ = A ^ 2 * ‖g‖ ^ 2 := by rw [tsum_mul_left, ← gapL2_norm_sq]; ring

private theorem GapSchur.summable_sq (h : GapSchur m A) (g : GapL2 ι') :
    Summable fun i => ‖∑' j, m i j * g j‖ ^ 2 :=
  summable_of_sum_le (fun i => by positivity) (h.sum_le g)

private def GapSchur.linear (h : GapSchur m A) : GapL2 ι' →ₗ[ℂ] GapL2 ι where
  toFun g := gapL2mk (fun i => ∑' j, m i j * g j) (h.summable_sq g)
  map_add' f g := by
    apply gapL2_ext; intro i
    simp only [gapL2mk_apply, lp.coeFn_add, Pi.add_apply, mul_add]
    exact (h.summable_apply f i).tsum_add (h.summable_apply g i)
  map_smul' c f := by
    apply gapL2_ext; intro i
    simp only [gapL2mk_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← tsum_mul_left]; congr 1; ext j; ring

/-- The Schur-test operator of a kernel. -/
def GapSchur.op (h : GapSchur m A) : GapL2 ι' →L[ℂ] GapL2 ι :=
  h.linear.mkContinuous A fun g => by
    apply gapL2_norm_le_of (by have := h.nonneg; positivity)
    have := Real.tsum_le_of_sum_le (fun i => by positivity) (h.sum_le g)
    calc _ ≤ A ^ 2 * ‖g‖ ^ 2 := this
      _ = (A * ‖g‖) ^ 2 := by ring

theorem GapSchur.op_apply (h : GapSchur m A) (g : GapL2 ι') (i : ι) :
    h.op g i = ∑' j, m i j * g j := rfl

theorem GapSchur.op_norm_le (h : GapSchur m A) : ‖h.op‖ ≤ A :=
  LinearMap.mkContinuous_norm_le _ h.nonneg _

theorem GapSchur.mono {A' : ℝ} (h : GapSchur m A) (hA : A ≤ A') : GapSchur m A' :=
  ⟨h.nonneg.trans hA, h.row_summable, fun i => (h.row_le i).trans hA, h.col_summable,
    fun j => (h.col_le j).trans hA⟩

end Schur

section Tensor

variable {α β : Type*}

theorem gap_summable_tensor_sq (u : GapL2 α) (v : GapL2 β) :
    Summable fun p : α × β => ‖u p.1 * v p.2‖ ^ 2 := by
  have := (gapL2_summable_sq u).mul_of_nonneg (gapL2_summable_sq v)
    (fun _ => by positivity) (fun _ => by positivity)
  refine this.congr fun p => ?_
  simp [mul_pow]

/-- The tensor product of two square-summable vectors. -/
def gapTensor (u : GapL2 α) (v : GapL2 β) : GapL2 (α × β) :=
  gapL2mk (fun p => u p.1 * v p.2) (gap_summable_tensor_sq u v)

@[simp] theorem gapTensor_apply (u : GapL2 α) (v : GapL2 β) (p : α × β) :
    gapTensor u v p = u p.1 * v p.2 := rfl

theorem gapTensor_norm (u : GapL2 α) (v : GapL2 β) : ‖gapTensor u v‖ = ‖u‖ * ‖v‖ := by
  have h1 : ‖gapTensor u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [gapL2_norm_sq, mul_pow, gapL2_norm_sq u, gapL2_norm_sq v]
    rw [tsum_mul_tsum_of_summable_norm (by simpa using gapL2_summable_sq u)
      (by simpa using gapL2_summable_sq v)]
    congr 1; ext p; simp [mul_pow]
  have := norm_nonneg (gapTensor u v)
  nlinarith [norm_nonneg u, norm_nonneg v, mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Tensoring with a fixed vector on the left, as a bounded operator. -/
def gapTensorLeft (u : GapL2 α) : GapL2 β →L[ℂ] GapL2 (α × β) :=
  LinearMap.mkContinuous
    { toFun := gapTensor u
      map_add' := fun v w => gapL2_ext fun p => by simp [mul_add]
      map_smul' := fun c v => gapL2_ext fun p => by simp; ring }
    ‖u‖ fun v => by simp [gapTensor_norm]

@[simp] theorem gapTensorLeft_apply (u : GapL2 α) (v : GapL2 β) :
    gapTensorLeft u v = gapTensor u v := rfl

end Tensor

section Tau

variable {ι : Type} [Fintype ι]

/-- The monomial vector `(ξ ^ b)_b` of a point of the open unit polydisc (zero outside). -/
def gapTau (ξ : ι → ℂ) : GapL2 (ι → ℕ) :=
  if h : ∀ i, ‖ξ i‖ < 1 then gapL2mk (gapMono ξ) (gap_summable_norm_mono_sq ξ h) else 0

theorem gapTau_apply {ξ : ι → ℂ} (h : ∀ i, ‖ξ i‖ < 1) (b : ι → ℕ) :
    gapTau ξ b = gapMono ξ b := by
  simp [gapTau, h]

end Tau

end GelfondSarnak.Spectral
