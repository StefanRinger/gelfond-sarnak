import GelfondSarnak.LocalLaws.OstReadout
import GelfondSarnak.LocalLaws.FibBridge
import GelfondSarnak.LocalLaws.MixedDigits

/-!
# Mixed laws: Fourier coefficients of the digit cells on `𝕋²`

Paper, Section `cllt:jointcentral`, Paragraph "Smoothed digits and absolute Fourier sums":
"For the other cell, denote the side vectors by `u, v`. The coefficient at `ℓ ∈ ℤ²` is bounded
by `C/((1+|ℓ·u|)(1+|ℓ·v|))` by integrating on the lifted parallelogram in its two parameters."

We use the Ostrowski cells of `PisotNumeration.COst` (at `α = 1/φ` they are the Fibonacci cells,
`fibInterface_holds`) and the digit readout `ostDigitRd` (`OstReadout.lean`).
This file proves:
* `mixed_tile_unique_n`: a cell does not meet its own nontrivial translates;
* the cells of one level form a fundamental domain of `ℤ²` (`mixed_cells_fd`), hence the
  unfolding `∫_{[0,1)²} G = ∑_M ∫_{cell M} G` for `ℤ²`-periodic `G`;
* `mixed_digitRd_coeff`: the Fourier coefficient of the digit readout is the sum over the cells
  of the parallelogram integrals, each a product of two one-dimensional integrals.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### A cell does not meet its own translates -/

/-- A cell of `PisotNumeration.COst` does not meet its nontrivial integer translates. The proof is that
of `PisotNumeration.COst.cost_tile_unique` (`PisotNumeration/COstCell.lean`), copied, with the conclusion extended
from the word to the translation vector. -/
theorem mixed_tile_unique_n (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (y : Fin 2 → ℝ) {M : ℕ} (hM : M ∈ topWords a lo h)
    (hJ : Jright a h (cflag a h M) - Jleft a h (cflag a h M) ≤ 1)
    {n₁ n₂ : Fin 2 → ℤ} (h₁ : y - castZ2 n₁ ∈ torusCell a lo h M)
    (h₂ : y - castZ2 n₂ ∈ torusCell a lo h M) : n₁ = n₂ := by
  obtain ⟨v₁, u₁, hv₁a, hv₁b, hu₁, he₁⟩ := h₁
  obtain ⟨v₂, u₂, hv₂a, hv₂b, hu₂, he₂⟩ := h₂
  have hH₁ := congrArg (Hform a h) he₁
  have hH₂ := congrArg (Hform a h) he₂
  rw [(cost_Hform_lin h 0 0 y n₁).1, (cost_Hform_lin h v₁ u₁ y n₁).2, cost_Hform_int] at hH₁
  rw [(cost_Hform_lin h 0 0 y n₂).1, (cost_Hform_lin h v₂ u₂ y n₂).2, cost_Hform_int] at hH₂
  set k₁ : ℤ := -(-1) ^ h * ((q a h : ℤ) * n₁ 0 - qPrev a h * n₁ 1)
  set k₂ : ℤ := -(-1) ^ h * ((q a h : ℤ) * n₂ 0 - qPrev a h * n₂ 1)
  have hv : v₁ = v₂ + ((k₂ - k₁ : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨w₁, hw₁, hW₁⟩ := cost_int_window hv₁a hv₁b rfl
  obtain ⟨w₂, hw₂, hW₂⟩ := cost_int_window hv₂a hv₂b rfl
  have hW : ⌊v₁ + 1 / 2⌋ = ⌊v₂ + 1 / 2⌋ + (k₂ - k₁) := by
    rw [hv, show v₂ + ((k₂ - k₁ : ℤ) : ℝ) + 1 / 2 = (v₂ + 1 / 2) + ((k₂ - k₁ : ℤ) : ℝ) by ring,
      Int.floor_add_intCast]
  set t := v₁ - ⌊v₁ + 1 / 2⌋
  have ht : v₂ - ⌊v₂ + 1 / 2⌋ = t := by simp only [t]; rw [hW, hv]; push_cast; ring
  obtain ⟨hU₁, hd₁⟩ := cost_concat hb hlo hloh hM hw₁
  obtain ⟨hU₂, hd₂⟩ := cost_concat hb hlo hloh hM hw₂
  have hc₁ := cost_concat_cflag hb hlo hloh hM hw₁
  have hc₂ := cost_concat_cflag hb hlo hloh hM hw₂
  set U₁ := M + w₁
  set U₂ := M + w₂
  obtain ⟨m₁, hm₁⟩ := cost_torus_lift (a := a) h U₁
  obtain ⟨m₂, hm₂⟩ := cost_torus_lift (a := a) h U₂
  have hv₁ : v₁ = U₁ + t := by
    have : ((⌊v₁ + 1 / 2⌋ : ℤ) : ℝ) = ((U₁ : ℕ) : ℝ) := by rw [hW₁]; push_cast; rfl
    simp only [t]; rw [this]; ring
  have hv₂ : v₂ = U₂ + t := by
    have : ((⌊v₂ + 1 / 2⌋ : ℤ) : ℝ) = ((U₂ : ℕ) : ℝ) := by rw [hW₂]; push_cast; rfl
    rw [← ht, this]; ring
  have hX : (alpha a * U₁ + u₁ - alpha a * U₂ - u₂) • lvec a h =
      castZ2 (n₂ + m₂ - n₁ - m₁) := by
    funext i
    have e1 := congrFun he₁ i
    have e2 := congrFun he₂ i
    have f1 := congrFun hm₁ i
    have f2 := congrFun hm₂ i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castZ2] at e1 e2 f1 f2 ⊢
    rw [hv₁] at e1; rw [hv₂] at e2
    push_cast
    linear_combination e2 - e1 + f2 - f1
  obtain ⟨k, hk⟩ := cost_lvec_int hX
  have hin₁ : inCell a h U₁ (alpha a * U₁ + u₁) := ⟨0, by rw [hc₁]; simpa using hu₁⟩
  have hin₂ : inCell a h U₂ (alpha a * U₁ + u₁) := ⟨k, by
    rw [hc₂]; convert hu₂ using 1; linarith⟩
  obtain ⟨_, _, huniq⟩ := cost_partition hb h (alpha a * U₁ + u₁)
  have hUU : U₁ = U₂ := (huniq _ ⟨hU₁, hin₁⟩).trans (huniq _ ⟨hU₂, hin₂⟩).symm
  -- the extension: equal completions, equal parameters, equal translations
  have hvv : v₁ = v₂ := by rw [hv₁, hv₂, hUU]
  have hUUr : ((U₁ : ℕ) : ℝ) = ((U₂ : ℕ) : ℝ) := by rw [hUU]
  have hk' : u₁ - u₂ = k := by rw [hUUr] at hk; linarith
  have huu : u₁ = u₂ := by
    have h1 := hu₁.1; have h2 := hu₁.2; have h3 := hu₂.1; have h4 := hu₂.2
    have hlt : |((k : ℤ) : ℝ)| < 1 := by rw [← hk', abs_lt]; constructor <;> linarith
    have hk0 : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at this; omega
    rw [hk0, Int.cast_zero] at hk'; linarith
  have hcast : castZ2 n₁ = castZ2 n₂ := by
    have e : y - castZ2 n₁ = y - castZ2 n₂ := by rw [he₁, he₂, hvv, huu]
    exact sub_right_injective e
  funext i
  have := congrFun hcast i
  simp only [castZ2] at this
  exact_mod_cast this

/-! ### The integer lattice and fundamental domains -/

/-- The integer lattice `ℤ² ⊂ ℝ²` as the `ℤ`-span of the standard basis. -/
abbrev mixedLat : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

theorem mixed_mem_lat (y : Fin 2 → ℝ) : y ∈ mixedLat ↔ ∃ n : Fin 2 → ℤ, y = castZ2 n := by
  rw [Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin 2)) y]
  simp only [Pi.basisFun_repr, Set.mem_range, eq_intCast]
  constructor
  · intro h
    choose n hn using h
    exact ⟨n, funext fun i => (hn i).symm⟩
  · rintro ⟨n, rfl⟩ i
    exact ⟨n i, rfl⟩

theorem mixed_castZ2_mem (n : Fin 2 → ℤ) : castZ2 n ∈ mixedLat :=
  (mixed_mem_lat _).2 ⟨n, rfl⟩

theorem mixed_lat_vadd (g : mixedLat) (y : Fin 2 → ℝ) : g +ᵥ y = (g : Fin 2 → ℝ) + y := rfl

instance mixedLat_vaddInvariant : VAddInvariantMeasure mixedLat (Fin 2 → ℝ) volume :=
  ⟨fun c s _ => by
    have : (fun x => c +ᵥ x) ⁻¹' s = (fun x => (c : Fin 2 → ℝ) + x) ⁻¹' s := rfl
    rw [this, measure_preimage_add]⟩

/-- The unit square is a fundamental domain of `ℤ²`. -/
theorem mixed_square_fd :
    IsAddFundamentalDomain mixedLat (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) volume := by
  rw [← ZSpan.fundamentalDomain_pi_basisFun]
  exact ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 2)) volume

open Classical in
/-- The union of the cells of the words on `[lo, h)`. -/
def mixedCellUnion (a : ℕ → ℕ) (lo h : ℕ) : Set (Fin 2 → ℝ) :=
  ⋃ M ∈ (range (q a h)).filter (· ∈ topWords a lo h), torusCell a lo h M

theorem mixed_cell_measurable (lo h M : ℕ) : MeasurableSet (torusCell a lo h M) := by
  have : torusCell a lo h M = {y | ((M : ℝ) - 1 / 2 ≤ Hform a h y ∧
      Hform a h y < M + lowerCount a lo M - 1 / 2) ∧
        Kform a h y ∈ J a h (cflag a h M)} := by
    ext y; exact cost_cell_iff y
  rw [this]
  have c1 := (cost_H_cont (a := a) h).measurable
  have c2 := (cost_K_cont (a := a) h).measurable
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact measurableSet_le measurable_const c1
  · exact measurableSet_lt c1 measurable_const
  · exact c2 measurableSet_Ico

theorem mixed_topWords_lt (hb : Bounded a A) {lo h M : ℕ} (hlo : lo ≤ h)
    (hM : M ∈ topWords a lo h) : M < q a h := ost_topWords_lt hb hlo hM

/-- The cells of one level form a fundamental domain of `ℤ²`. -/
theorem mixed_cells_fd (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (hJ : ∀ M ∈ topWords a lo h, Jright a h (cflag a h M) - Jleft a h (cflag a h M) ≤ 1) :
    IsAddFundamentalDomain mixedLat (mixedCellUnion a lo h) volume := by
  classical
  refine IsAddFundamentalDomain.mk' ?_ fun y => ?_
  · refine (MeasurableSet.biUnion (Finset.countable_toSet _) fun M _ =>
      mixed_cell_measurable lo h M).nullMeasurableSet
  · obtain ⟨M, ⟨hM, n, hn⟩, -⟩ := (cost_cell_tiling hb hlo hloh).1 y
    refine ⟨⟨-castZ2 n, Submodule.neg_mem _ (mixed_castZ2_mem n)⟩, ?_, ?_⟩
    · simp only [mixedCellUnion, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
        exists_prop, mixed_lat_vadd]
      refine ⟨M, ⟨mixed_topWords_lt hb hloh.le hM, hM⟩, ?_⟩
      rw [neg_add_eq_sub]; exact hn
    · rintro g hg
      simp only [mixedCellUnion, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
        exists_prop, mixed_lat_vadd] at hg
      obtain ⟨M', ⟨-, hM'⟩, hg'⟩ := hg
      obtain ⟨m, hm⟩ := (mixed_mem_lat _).1 g.2
      have hg'' : y - castZ2 (-m) ∈ torusCell a lo h M' := by
        have : y - castZ2 (-m) = (g : Fin 2 → ℝ) + y := by
          rw [hm]; funext i; simp [castZ2]; ring
        rw [this]; exact hg'
      have hMM : M' = M := cost_tile_unique hb hlo hloh y hM' hM hg'' hn
      subst hMM
      have hnn := mixed_tile_unique_n hb hlo hloh y hM' (hJ M' hM') hg'' hn
      apply Subtype.ext
      simp only
      rw [hm, ← hnn]
      funext i; simp [castZ2]

/-- Unfolding: for a `ℤ²`-periodic `G` the integral over the unit square is the integral over
the union of the cells. -/
theorem mixed_unfold (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (hJ : ∀ M ∈ topWords a lo h, Jright a h (cflag a h M) - Jleft a h (cflag a h M) ≤ 1)
    (G : (Fin 2 → ℝ) → ℂ) (hG : ∀ (n : Fin 2 → ℤ) (y : Fin 2 → ℝ), G (castZ2 n + y) = G y) :
    ∫ y in Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1), G y =
      ∫ y in mixedCellUnion a lo h, G y := by
  refine mixed_square_fd.setIntegral_eq (mixed_cells_fd hb hlo hloh hJ) fun g y => ?_
  obtain ⟨m, hm⟩ := (mixed_mem_lat _).1 g.2
  rw [mixed_lat_vadd, hm, hG]

/-! ### Torus integrals and the phase -/

open UnitAddTorus in
theorem mixed_torus_integral {ι : Type} [Fintype ι] (g : UnitAddTorus ι → ℂ)
    (hg : AEStronglyMeasurable g volume) :
    ∫ x, g x = ∫ y in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), g (ostProj y) := by
  have h := ost_mp_torus (ι := ι)
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hg), h.map_eq]

theorem mixed_eR_int (n : ℤ) : eR n = 1 := by
  unfold eR
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- The phase `e(-k·y)` on `ℝ²`. -/
def mixedCellPhase (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) : ℂ := eR (-∑ m, (k m : ℝ) * y m)

theorem mixedCellPhase_periodic (k n : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    mixedCellPhase k (castZ2 n + y) = mixedCellPhase k y := by
  unfold mixedCellPhase
  have : -∑ m, (k m : ℝ) * (castZ2 n + y) m =
      -∑ m, (k m : ℝ) * y m + ((-∑ m, k m * n m : ℤ) : ℝ) := by
    simp only [Pi.add_apply, castZ2, Fin.sum_univ_two]; push_cast; ring
  rw [this, ost_eR_add, mixed_eR_int, mul_one]

theorem mixedCellPhase_norm (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) : ‖mixedCellPhase k y‖ = 1 :=
  ost_eR_norm _

theorem mixedCellPhase_continuous (k : Fin 2 → ℤ) : Continuous (mixedCellPhase k) := by
  unfold mixedCellPhase eR; fun_prop

open UnitAddTorus in
/-- The Fourier coefficient of the digit readout as an integral over the unit square. -/
theorem mixed_digitRd_coeff_square (i : ℕ) (k : Fin 2 → ℤ) :
    mFourierCoeff (ostDigitRd a A i) k =
      ∫ y in Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1),
        mixedCellPhase k y * (ostDigitF a i y / A) := by
  rw [mFourierCoeff_eq_integral_volume]
  refine (mixed_torus_integral (ι := Fin 2) (fun t => mFourier (-k) t * ostDigitRd a A i t)
    (((mFourier (-k)).continuous.aestronglyMeasurable).mul
      (ostDigitRd_measurable i).aestronglyMeasurable)).trans ?_
  congr 1; funext y
  rw [ost_mFourier_proj, ostDigitRd_proj]
  unfold mixedCellPhase
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- The digit reading is constant on a cell. -/
theorem mixed_digitF_on_cell (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) {M : ℕ}
    (hM : M ∈ topWords a i (i + 1)) {y : Fin 2 → ℝ} (hy : y ∈ torusCell a i (i + 1) M) :
    ostDigitF a i y = digit a i M := by
  obtain ⟨M', hM', ⟨n, hn⟩, hF⟩ := ostDigitF_eq hb hi y
  have h0 : y - castZ2 0 = y := by funext j; simp [castZ2]
  have hy' : y - castZ2 0 ∈ torusCell a i (i + 1) M := by rw [h0]; exact hy
  rw [hF, cost_tile_unique hb hi (Nat.lt_succ_self i) y hM' hM hn hy']

/-! ### Integrals over one cell -/

/-- The coordinate box `[M - 1/2, M + R - 1/2) × J` of a cell. -/
def mixedCellBox (a : ℕ → ℕ) (lo h M : ℕ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi ![Set.Ico ((M : ℝ) - 1 / 2) (M + lowerCount a lo M - 1 / 2), J a h (cflag a h M)]

theorem mixed_cell_eq_preimage (lo h M : ℕ) :
    torusCell a lo h M = psiLin a h ⁻¹' mixedCellBox a lo h M := by
  ext y
  rw [cost_cell_iff, Set.mem_preimage, mixedCellBox, Set.mem_univ_pi, Fin.forall_fin_two,
    cost_psi_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ico]

theorem mixed_psi_det_ne (h : ℕ) : LinearMap.det (psiLin a h) ≠ 0 := by
  rw [cost_psi_det]; simp

theorem mixed_psi_mp (h : ℕ) : MeasurePreserving (psiLin a h) volume volume := by
  refine ⟨(psiLin a h).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (mixed_psi_det_ne h), cost_psi_det]
  have : |(-(-1 : ℝ) ^ h)⁻¹| = 1 := by simp
  rw [this]; simp

theorem mixed_psi_emb (h : ℕ) : MeasurableEmbedding (psiLin a h) :=
  ((psiLin a h).equivOfDetNeZero (mixed_psi_det_ne h)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

theorem mixedCellPhase_psi (h : ℕ) (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    mixedCellPhase k y = eR (-(psiLin a h y 0 * ∑ m, (k m : ℝ) * bvec a h m)) *
      eR (-(psiLin a h y 1 * ∑ m, (k m : ℝ) * lvec a h m)) := by
  rw [← ost_eR_add, cost_psi_apply]
  conv_lhs => rw [cost_HK_recon (a := a) h y]
  unfold mixedCellPhase
  congr 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.sum_univ_two]
  ring

theorem mixed_box_integral (S : Fin 2 → Set ℝ) (f : Fin 2 → ℝ → ℂ) :
    ∫ z in Set.univ.pi S, ∏ i, f i (z i) = ∏ i, ∫ s in S i, f i s := by
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (μ := fun i => (volume : Measure ℝ).restrict (S i)) f

/-- The integral of the phase over a cell, in the two parameters of the parallelogram. -/
theorem mixed_cell_integral (lo h M : ℕ) (k : Fin 2 → ℤ) :
    ∫ y in torusCell a lo h M, mixedCellPhase k y =
      (∫ s in Set.Ico ((M : ℝ) - 1 / 2) (M + lowerCount a lo M - 1 / 2),
          eR (-(s * ∑ m, (k m : ℝ) * bvec a h m))) *
        ∫ s in J a h (cflag a h M), eR (-(s * ∑ m, (k m : ℝ) * lvec a h m)) := by
  set f : Fin 2 → ℝ → ℂ := ![fun s => eR (-(s * ∑ m, (k m : ℝ) * bvec a h m)),
    fun s => eR (-(s * ∑ m, (k m : ℝ) * lvec a h m))] with hf
  have key : ∫ y in torusCell a lo h M, mixedCellPhase k y =
      ∫ y in psiLin a h ⁻¹' mixedCellBox a lo h M,
        (fun z : Fin 2 → ℝ => ∏ i, f i (z i)) (psiLin a h y) := by
    rw [mixed_cell_eq_preimage]
    congr 1; funext y
    rw [mixedCellPhase_psi (a := a) h k y]
    show _ = ∏ i, f i (psiLin a h y i)
    rw [Fin.prod_univ_two]
    simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [key]
  refine ((mixed_psi_mp (a := a) h).setIntegral_preimage_emb (mixed_psi_emb (a := a) h)
    (fun z : Fin 2 → ℝ => ∏ i, f i (z i)) (mixedCellBox a lo h M)).trans ?_
  rw [mixedCellBox, mixed_box_integral, Fin.prod_univ_two]
  simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### One-dimensional integrals of the phase -/

theorem mixed_eR_neg_mul (s β : ℝ) :
    eR (-(s * β)) = Complex.exp ((-(2 * (Real.pi : ℂ) * β) * Complex.I) * s) := by
  unfold eR; congr 1; push_cast; ring

theorem mixed_ico_integral_le_len {l r : ℝ} (hlr : l ≤ r) (β : ℝ) :
    ‖∫ s in Set.Ico l r, eR (-(s * β))‖ ≤ r - l := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico l r) (C := 1)
    (f := fun s => eR (-(s * β))) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    (fun s _ => (ost_eR_norm _).le)
  rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), one_mul] at this
  exact this

theorem mixed_ico_integral_le_inv {l r : ℝ} (hlr : l ≤ r) {β : ℝ} (hβ : β ≠ 0) :
    ‖∫ s in Set.Ico l r, eR (-(s * β))‖ ≤ 1 / (Real.pi * |β|) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
  set c : ℂ := -(2 * (Real.pi : ℂ) * β) * Complex.I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_))
      Complex.I_ne_zero
    · exact_mod_cast Real.pi_ne_zero
    · exact_mod_cast hβ
  simp_rw [mixed_eR_neg_mul]
  rw [integral_exp_mul_complex hc0, norm_div]
  have hcn : ‖c‖ = 2 * Real.pi * |β| := by
    rw [hc, norm_mul, Complex.norm_I, mul_one, norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have hre : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    have : (c * (x : ℂ)).re = 0 := by
      rw [hc]; simp
    rw [this, Real.exp_zero]
  have hnum : ‖Complex.exp (c * r) - Complex.exp (c * l)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hre, hre]; norm_num
  have hpos : 0 < 2 * Real.pi * |β| := by
    have := abs_pos.2 hβ; positivity
  rw [hcn, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [Real.pi_pos, abs_nonneg β]

/-- `‖∫_{[l, r)} e(-sβ) ds‖ ≤ 2ℓ/(1 + ℓ|β|)` with `ℓ = r - l`. -/
theorem mixed_ico_integral_le {l r : ℝ} (hlr : l ≤ r) (β : ℝ) :
    ‖∫ s in Set.Ico l r, eR (-(s * β))‖ ≤ 2 * (r - l) / (1 + (r - l) * |β|) := by
  have hℓ : 0 ≤ r - l := by linarith
  have hden : 0 < 1 + (r - l) * |β| := by positivity
  rw [le_div_iff₀ hden]
  rcases le_or_gt ((r - l) * |β|) 1 with hsmall | hlarge
  · have := mixed_ico_integral_le_len hlr β
    have h2 : (1 + (r - l) * |β|) ≤ 2 := by linarith
    calc ‖∫ s in Set.Ico l r, eR (-(s * β))‖ * (1 + (r - l) * |β|)
        ≤ (r - l) * 2 := mul_le_mul this h2 hden.le hℓ
      _ = 2 * (r - l) := by ring
  · have hβ : β ≠ 0 := by
      rintro rfl; simp at hlarge; linarith
    have hb := abs_pos.2 hβ
    have := mixed_ico_integral_le_inv hlr hβ
    have hn := norm_nonneg (∫ s in Set.Ico l r, eR (-(s * β)))
    calc ‖∫ s in Set.Ico l r, eR (-(s * β))‖ * (1 + (r - l) * |β|)
        ≤ 1 / (Real.pi * |β|) * (1 + (r - l) * |β|) := mul_le_mul_of_nonneg_right this hden.le
      _ ≤ 2 * (r - l) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        have := Real.pi_gt_three
        nlinarith

/-! ### The Fourier coefficients of the digit readout -/

theorem mixed_cell_volume_lt (lo h M : ℕ) : volume (torusCell a lo h M) < ⊤ := by
  rw [mixed_cell_eq_preimage, cost_psi_preimage_volume, mixedCellBox, volume_pi_pi,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, J, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

open UnitAddTorus in
/-- The Fourier coefficient of the digit readout: a sum over the cells of the parallelogram
integrals of the phase. -/
theorem mixed_digitRd_coeff (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i)
    (hJ : ∀ M ∈ topWords a i (i + 1),
      Jright a (i + 1) (cflag a (i + 1) M) - Jleft a (i + 1) (cflag a (i + 1) M) ≤ 1)
    (k : Fin 2 → ℤ) :
    mFourierCoeff (ostDigitRd a A i) k =
      ∑ M ∈ ostWords a i, ((digit a i M : ℂ) / A) *
        ∫ y in torusCell a i (i + 1) M, mixedCellPhase k y := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  rw [mixed_digitRd_coeff_square, mixed_unfold hb hi (Nat.lt_succ_self i) hJ]
  · show ∫ y in ⋃ M ∈ ostWords a i, torusCell a i (i + 1) M,
        mixedCellPhase k y * (ostDigitF a i y / A) = _
    rw [integral_biUnion_finset]
    · refine Finset.sum_congr rfl fun M hM => ?_
      have hM' := (ost_mem_words hb).1 hM
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (mixed_cell_measurable _ _ _) fun y hy => ?_
      rw [mixed_digitF_on_cell hb hi hM' hy]; ring
    · intro M _; exact mixed_cell_measurable _ _ _
    · intro M hM M' hM' hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy hy'
      have h0 : y - castZ2 0 = y := by funext j; simp [castZ2]
      exact hne (cost_tile_unique hb hi (Nat.lt_succ_self i) y ((ost_mem_words hb).1 hM)
        ((ost_mem_words hb).1 hM') (by rw [h0]; exact hy) (by rw [h0]; exact hy'))
    · intro M _
      refine Measure.integrableOn_of_bounded (M := A) (mixed_cell_volume_lt _ _ _).ne
        (((mixedCellPhase_continuous k).measurable.mul
          ((ostDigitF_measurable i).div_const _)).aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, mixedCellPhase_norm, one_mul, norm_div, Complex.norm_natCast]
      have := ostDigitF_norm_le hb hi y
      calc ‖ostDigitF a i y‖ / A ≤ ‖ostDigitF a i y‖ :=
            div_le_self (norm_nonneg _) hA
        _ ≤ A := this
  · intro n y
    rw [mixedCellPhase_periodic]
    congr 2
    have : castZ2 n + y = y - castZ2 (-n) := by funext j; simp [castZ2]; ring
    rw [this, ostDigitF_shift]

/-- The parallelogram integral is at most `4Rℓ / ((1 + R|k·b|)(1 + ℓ|k·l|))`. -/
theorem mixed_cell_integral_le (lo h M : ℕ) (k : Fin 2 → ℤ)
    (hJle : Jleft a h (cflag a h M) ≤ Jright a h (cflag a h M)) :
    ‖∫ y in torusCell a lo h M, mixedCellPhase k y‖ ≤
      2 * (lowerCount a lo M : ℝ) / (1 + (lowerCount a lo M : ℝ) * |∑ m, (k m : ℝ) * bvec a h m|) *
        (2 * (Jright a h (cflag a h M) - Jleft a h (cflag a h M)) /
          (1 + (Jright a h (cflag a h M) - Jleft a h (cflag a h M)) *
            |∑ m, (k m : ℝ) * lvec a h m|)) := by
  rw [mixed_cell_integral, norm_mul]
  have h1 := mixed_ico_integral_le (l := (M : ℝ) - 1 / 2) (r := M + lowerCount a lo M - 1 / 2)
    (by have := Nat.cast_nonneg (α := ℝ) (lowerCount a lo M); linarith)
    (∑ m, (k m : ℝ) * bvec a h m)
  have h2 := mixed_ico_integral_le hJle (∑ m, (k m : ℝ) * lvec a h m)
  rw [show (M : ℝ) + lowerCount a lo M - 1 / 2 - (M - 1 / 2) = lowerCount a lo M by ring] at h1
  exact mul_le_mul h1 h2 (norm_nonneg _) (by
    have := Nat.cast_nonneg (α := ℝ) (lowerCount a lo M)
    positivity)

/-! ### Lattice sums -/

theorem mixed_sum_Icc_inv_le (N : ℕ) :
    ∑ x ∈ Finset.Icc (-(N : ℤ)) N, 1 / (1 + |(x : ℝ)|) ≤ 2 * (1 + Real.log (N + 1)) := by
  set S₁ : Finset ℤ := (range (N + 1)).image (fun j : ℕ => (j : ℤ))
  set S₂ : Finset ℤ := (range (N + 1)).image (fun j : ℕ => -(j : ℤ))
  have hsub : Finset.Icc (-(N : ℤ)) N ⊆ S₁ ∪ S₂ := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_union]
    rcases le_or_gt 0 x with h0 | h0
    · left; exact Finset.mem_image.2 ⟨x.toNat, Finset.mem_range.2 (by omega), by omega⟩
    · right; exact Finset.mem_image.2 ⟨(-x).toNat, Finset.mem_range.2 (by omega), by omega⟩
  have hnn : ∀ x : ℤ, 0 ≤ 1 / (1 + |(x : ℝ)|) := fun x => by positivity
  have hharm : ∑ j ∈ range (N + 1), 1 / (1 + (j : ℝ)) ≤ 1 + Real.log (N + 1) := by
    have := harmonic_le_one_add_log (N + 1)
    have e : ((harmonic (N + 1) : ℚ) : ℝ) = ∑ j ∈ range (N + 1), 1 / (1 + (j : ℝ)) := by
      rw [harmonic]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_div, add_comm]
    rw [← e]; push_cast at this ⊢; exact this
  have e1 : ∑ x ∈ S₁, 1 / (1 + |(x : ℝ)|) = ∑ j ∈ range (N + 1), 1 / (1 + (j : ℝ)) := by
    rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [abs_of_nonneg (by positivity)]
  have e2 : ∑ x ∈ S₂, 1 / (1 + |(x : ℝ)|) = ∑ j ∈ range (N + 1), 1 / (1 + (j : ℝ)) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
  calc ∑ x ∈ Finset.Icc (-(N : ℤ)) N, 1 / (1 + |(x : ℝ)|)
      ≤ ∑ x ∈ S₁ ∪ S₂, 1 / (1 + |(x : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hnn x
    _ ≤ ∑ x ∈ S₁, 1 / (1 + |(x : ℝ)|) + ∑ x ∈ S₂, 1 / (1 + |(x : ℝ)|) := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ x ∈ S₁ ∩ S₂, 1 / (1 + |(x : ℝ)|) := Finset.sum_nonneg fun x _ => hnn x
        linarith
    _ ≤ 2 * (1 + Real.log (N + 1)) := by rw [e1, e2]; linarith

theorem mixed_inv_floor_le (x : ℝ) : 1 / (1 + |x|) ≤ 2 * (1 / (1 + |((⌊x⌋ : ℤ) : ℝ)|)) := by
  have hf1 := Int.floor_le x
  have hf2 := Int.lt_floor_add_one x
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rcases le_or_gt 0 ((⌊x⌋ : ℤ) : ℝ) with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith
  · have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ -1 := by
      have : ⌊x⌋ ≤ -1 := by
        have : (⌊x⌋ : ℤ) < 0 := by exact_mod_cast h0
        omega
      exact_mod_cast this
    rw [abs_of_neg h0]
    have := neg_abs_le x
    have := le_abs_self x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_neg hx]; linarith

theorem mixed_torusBox_card (K : ℕ) : (torusBox (ι := Fin 2) K).card = (2 * K + 1) ^ 2 := by
  rw [torusBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1; omega

theorem mixed_dot_sub (k k' : Fin 2 → ℤ) (u : Fin 2 → ℝ) :
    ∑ m, ((k - k') m : ℝ) * u m = ∑ m, (k m : ℝ) * u m - ∑ m, (k' m : ℝ) * u m := by
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

/-- Paper, Paragraph "Smoothed digits and absolute Fourier sums": "the image of the integer
lattice under `ℓ ↦ (ℓ·u, ℓ·v)` has `O(1)` points per unit square, since the inverse map has
bounded norm. Summing over `‖ℓ‖_∞ ≤ D₁` gives absolute sum `O((1 + log D₁)²)`." -/
theorem mixed_lattice_sum {u v : Fin 2 → ℝ} {C₁ δ₀ : ℝ} (hC₁ : 0 < C₁)
    (hu : ∀ m, |u m| ≤ C₁) (hv : ∀ m, |v m| ≤ C₁) (hδ₀ : 0 < δ₀)
    (hdet : δ₀ ≤ |u 0 * v 1 - u 1 * v 0|) (K : ℕ) :
    ∑ k ∈ torusBox K, 1 / ((1 + |∑ m, (k m : ℝ) * u m|) * (1 + |∑ m, (k m : ℝ) * v m|)) ≤
      4 * ((2 * ⌊2 * C₁ / δ₀⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
        (2 * (1 + Real.log (2 * C₁ * K + 3))) ^ 2 := by
  classical
  set B := ⌊2 * C₁ / δ₀⌋₊
  set N := ⌈2 * C₁ * K⌉₊ + 1
  set P : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  set p : (Fin 2 → ℤ) → ℤ × ℤ := fun k =>
    (⌊∑ m, (k m : ℝ) * u m⌋, ⌊∑ m, (k m : ℝ) * v m⌋)
  set G : ℤ × ℤ → ℝ := fun x => 4 * (1 / (1 + |(x.1 : ℝ)|) * (1 / (1 + |(x.2 : ℝ)|)))
  have hG0 : ∀ x, 0 ≤ G x := fun x => by positivity
  -- the sizes
  have hdot : ∀ k ∈ torusBox K, ∀ w : Fin 2 → ℝ, (∀ m, |w m| ≤ C₁) →
      |∑ m, (k m : ℝ) * w m| ≤ 2 * C₁ * K := by
    intro k hk w hw
    have hkm : ∀ m, |(k m : ℝ)| ≤ K := fun m => by
      have := (Fintype.mem_piFinset.1 hk) m
      rw [Finset.mem_Icc] at this
      rw [abs_le]; constructor <;> [exact_mod_cast (by push_cast at this ⊢; linarith [this.1]);
        exact_mod_cast this.2]
    rw [Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h0 := mul_le_mul (hkm 0) (hw 0) (abs_nonneg _) (Nat.cast_nonneg K)
    have h1 := mul_le_mul (hkm 1) (hw 1) (abs_nonneg _) (Nat.cast_nonneg K)
    linarith
  have hfl : ∀ x : ℝ, |x| ≤ 2 * C₁ * K → ⌊x⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
    intro x hx
    rw [abs_le] at hx
    have hc := Nat.le_ceil (2 * C₁ * K)
    rw [Finset.mem_Icc]
    constructor
    · have : (-(N : ℤ) : ℝ) ≤ ⌊x⌋ := by
        have := Int.lt_floor_add_one x
        push_cast [N]; linarith
      exact_mod_cast this
    · have : ((⌊x⌋ : ℤ) : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le x
        push_cast [N]; linarith
      exact_mod_cast this
  have hpP : ∀ k ∈ torusBox K, p k ∈ P := fun k hk =>
    Finset.mem_product.2 ⟨hfl _ (hdot k hk u hu), hfl _ (hdot k hk v hv)⟩
  -- the fibres have bounded size
  have hfib : ∀ x : ℤ × ℤ, (((torusBox K).filter (fun k => p k = x)).card : ℝ) ≤
      ((2 * B + 1 : ℕ) : ℝ) ^ 2 := by
    intro x
    set S := (torusBox K).filter (fun k => p k = x)
    rcases S.eq_empty_or_nonempty with hS | ⟨k₀, hk₀⟩
    · rw [hS, Finset.card_empty, Nat.cast_zero]; positivity
    · have himg : S.image (fun k => k - k₀) ⊆ torusBox B := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hd
        have hk' := (Finset.mem_filter.1 hk).2
        have hk₀' := (Finset.mem_filter.1 hk₀).2
        have e : p k = p k₀ := hk'.trans hk₀'.symm
        simp only [p, Prod.mk.injEq] at e
        have hdu := Int.abs_sub_lt_one_of_floor_eq_floor e.1
        have hdv := Int.abs_sub_lt_one_of_floor_eq_floor e.2
        rw [← mixed_dot_sub] at hdu hdv
        set X := ∑ m, ((k - k₀) m : ℝ) * u m
        set Y := ∑ m, ((k - k₀) m : ℝ) * v m
        set d0 : ℝ := ((k - k₀) 0 : ℝ)
        set d1 : ℝ := ((k - k₀) 1 : ℝ)
        have hX : X = d0 * u 0 + d1 * u 1 := by simp only [X, Fin.sum_univ_two]; rfl
        have hY : Y = d0 * v 0 + d1 * v 1 := by simp only [Y, Fin.sum_univ_two]; rfl
        set D := u 0 * v 1 - u 1 * v 0
        have e0 : d0 * D = X * v 1 - Y * u 1 := by rw [hX, hY]; ring
        have e1 : d1 * D = Y * u 0 - X * v 0 := by rw [hX, hY]; ring
        have hbd : ∀ z : ℝ, z * D = X * v 1 - Y * u 1 ∨ z * D = Y * u 0 - X * v 0 →
            |z| ≤ 2 * C₁ / δ₀ := by
          intro z hz
          rw [le_div_iff₀ hδ₀]
          have hzD : |z| * δ₀ ≤ |z * D| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
          refine hzD.trans ?_
          have hX1 := hdu.le; have hY1 := hdv.le
          rcases hz with hz | hz <;> rw [hz] <;> refine (abs_sub _ _).trans ?_ <;>
            rw [abs_mul, abs_mul]
          · have := mul_le_mul hX1 (hv 1) (abs_nonneg _) zero_le_one
            have := mul_le_mul hY1 (hu 1) (abs_nonneg _) zero_le_one
            linarith
          · have := mul_le_mul hY1 (hu 0) (abs_nonneg _) zero_le_one
            have := mul_le_mul hX1 (hv 0) (abs_nonneg _) zero_le_one
            linarith
        have hB : ∀ z : ℤ, |(z : ℝ)| ≤ 2 * C₁ / δ₀ → -(B : ℤ) ≤ z ∧ z ≤ B := by
          intro z hz
          have key : ∀ w : ℤ, 0 ≤ w → (w : ℝ) ≤ 2 * C₁ / δ₀ → w ≤ B := by
            intro w hw hw'
            have : w.toNat ≤ B := Nat.le_floor (by
              rw [show ((w.toNat : ℕ) : ℝ) = (w : ℝ) by exact_mod_cast Int.toNat_of_nonneg hw]
              exact hw')
            omega
          rw [abs_le] at hz
          constructor
          · rcases le_or_gt 0 z with h | h
            · omega
            · have := key (-z) (by omega) (by push_cast; linarith)
              omega
          · rcases le_or_gt z 0 with h | h
            · omega
            · exact key z h.le hz.2
        refine Fintype.mem_piFinset.2 fun m => ?_
        rw [Finset.mem_Icc]
        fin_cases m
        · exact hB _ (hbd d0 (Or.inl e0))
        · exact hB _ (hbd d1 (Or.inr e1))
      have hinj : Set.InjOn (fun k : Fin 2 → ℤ => k - k₀) S := fun k _ k' _ h => by
        simpa using h
      have := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj, mixed_torusBox_card] at this
      exact_mod_cast this
  -- the sum
  calc ∑ k ∈ torusBox K, 1 / ((1 + |∑ m, (k m : ℝ) * u m|) * (1 + |∑ m, (k m : ℝ) * v m|))
      ≤ ∑ k ∈ torusBox K, G (p k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := mixed_inv_floor_le (∑ m, (k m : ℝ) * u m)
        have h2 := mixed_inv_floor_le (∑ m, (k m : ℝ) * v m)
        simp only [G, p]
        rw [← one_div_mul_one_div]
        calc 1 / (1 + |∑ m, (k m : ℝ) * u m|) * (1 / (1 + |∑ m, (k m : ℝ) * v m|))
            ≤ (2 * (1 / (1 + |((⌊∑ m, (k m : ℝ) * u m⌋ : ℤ) : ℝ)|))) *
              (2 * (1 / (1 + |((⌊∑ m, (k m : ℝ) * v m⌋ : ℤ) : ℝ)|))) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = _ := by ring
    _ = ∑ x ∈ P, G x * (((torusBox K).filter (fun k => p k = x)).card : ℝ) := by
        rw [Finset.sum_comp]
        rw [← Finset.sum_subset (Finset.image_subset_iff.2 hpP)]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [nsmul_eq_mul, mul_comm]
        · intro x _ hx
          have : (torusBox K).filter (fun k => p k = x) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk hkx
            exact hx (Finset.mem_image.2 ⟨k, hk, hkx⟩)
          rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
    _ ≤ ∑ x ∈ P, G x * ((2 * B + 1 : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfib x) (hG0 x)
    _ = 4 * ((2 * B + 1 : ℕ) : ℝ) ^ 2 *
          ((∑ x ∈ Finset.Icc (-(N : ℤ)) N, 1 / (1 + |(x : ℝ)|)) *
            ∑ x ∈ Finset.Icc (-(N : ℤ)) N, 1 / (1 + |(x : ℝ)|)) := by
        rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [G]; ring
    _ ≤ 4 * ((2 * B + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (2 * C₁ * K + 3))) ^ 2 := by
        have hs := mixed_sum_Icc_inv_le N
        have hs0 : 0 ≤ ∑ x ∈ Finset.Icc (-(N : ℤ)) N, 1 / (1 + |(x : ℝ)|) :=
          Finset.sum_nonneg fun x _ => by positivity
        have hlog : Real.log (N + 1) ≤ Real.log (2 * C₁ * K + 3) := by
          refine Real.log_le_log (by positivity) ?_
          have := Nat.ceil_lt_add_one (show 0 ≤ 2 * C₁ * K by positivity)
          push_cast [N]; linarith
        have hs' : ∑ x ∈ Finset.Icc (-(N : ℤ)) N, 1 / (1 + |(x : ℝ)|) ≤
            2 * (1 + Real.log (2 * C₁ * K + 3)) := by
          have : (((N : ℕ) : ℝ) + 1) = (N : ℝ) + 1 := rfl
          linarith
        rw [sq (2 * (1 + Real.log (2 * C₁ * K + 3)))]
        exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self hs0 hs') (by positivity)

end GelfondSarnak.LocalLaws
