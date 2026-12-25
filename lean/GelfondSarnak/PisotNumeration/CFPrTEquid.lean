import GelfondSarnak.PisotNumeration.CFPrTHaar
import GelfondSarnak.PisotNumeration.CFPrmCalib
import GelfondSarnak.PisotNumeration.CTermTableModes
import GelfondSarnak.PisotNumeration.CTermHaarGrid
import GelfondSarnak.PisotNumeration.CTermHyperTable

/-!
# The class laws of the tables along input classes

Paper, Lemma `c:ray-tori`, eq. `c:class-torus-law`, for the (discontinuous) terminal tables:
on the input class `v ≡ r (mod M)`, `M = qM'`, the torus point is `x_v = v x_1` with
`x_1 = (a + Uα)/M'`, so `x_{r+Mm} ≡ x_r + qU(mα) (mod ℤ^d)`, and `mα mod 1` is the parameter of
Lemma `c:table-modes` with `s = 1`, `T = 1`. For a function `g` whose affine pullbacks are
constant off finitely many hyperplanes (as the tables are, by the proof of `c:ray-tori`), the
fixed-`H` part of Lemma `c:table-modes` with `H → ∞` gives the class means
`(1/K) ∑_{m<K} g(x_{r+Mm}) → ∫ g(x_r + Ut) dt`, the class law `ν_{r,M}` (via
`cfprt_haar_affine` for the scaling by `q`).

* `CFPrTAffPW g`: the affine pullbacks of `g` are piecewise constant;
* `cfprtLaw U g x = ∫_{[0,1)^{d−1}} g(x + Ut) dt`;
* `cfprt_class_tendsto`: the class means of `g(x_v)` tend to `cfprtLaw U g x_r`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Filter MeasureTheory

open scoped Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The affine pullbacks `θ ↦ g(x₀ + Vθ)` of `g` to cubes are constant off finitely many affine
hyperplanes (Paper, c:ray-tori, proof). -/
def CFPrTAffPW (g : (Fin (dimP β) → ℝ) → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ),
    ∃ F : Finset ((ι → ℝ) × ℝ), ∀ θ ∈ cTermCube ι, ∀ θ' ∈ cTermCube ι,
      (∀ p ∈ F, SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) →
        g (ctermXa (β := β) x0 V θ) = g (ctermXa (β := β) x0 V θ')

/-- The class law `ν`: `∫_{[0,1)^{d−1}} g(x + Ut) dt` (Paper, eq. `c:class-torus-law`). -/
def cfprtLaw (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (g : (Fin (dimP β) → ℝ) → ℂ)
    (x : Fin (dimP β) → ℝ) : ℂ :=
  ∫ t in cTermCube (Fin (dimP β - 1)), g (ctermXa (β := β) x (fun k p => (U k p : ℝ)) t)

theorem cfprt_aesm {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1) (hpw : CFPrTAffPW g)
    {ι : Type} [Fintype ι] [DecidableEq ι] (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) :
    AEStronglyMeasurable (fun t => g (ctermXa (β := β) x0 V t))
      (volume.restrict (cTermCube ι)) := by
  obtain ⟨F, hF⟩ := hpw ι x0 V
  obtain ⟨g', hg'm, -, hg'eq⟩ := cterm_piecewise_measurable
    (f := fun t => g (ctermXa (β := β) x0 V t)) (fun t => hg1 _) F hF
  refine hg'm.aestronglyMeasurable.congr ?_
  exact ae_restrict_of_forall_mem cfprt_measurableSet_cube fun t ht => hg'eq t ht

theorem cfprt_piecewise {g : (Fin (dimP β) → ℝ) → ℂ} (hpw : CFPrTAffPW g)
    {ι : Type} [Fintype ι] (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) :
    ∃ N : ℕ, ∀ N' : ℝ, (N : ℝ) ≤ N' →
      CTermPiecewise (fun θ => g (ctermXa (β := β) x0 V θ)) N' := by
  obtain ⟨F, hF⟩ := hpw ι x0 V
  exact ⟨F.card, fun N' hN' => cterm_piecewise_of_signs _ F N' hN' hF⟩

/-! ### Sums along a class -/

theorem cfprt_count_succ {M : ℕ} (r : ZMod M) (N : ℕ) :
    progressionCount M r (N + 1) =
      progressionCount M r N + if (N : ZMod M) = r then 1 else 0 := by
  unfold progressionCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cfprt_eq_of_class {M : ℕ} (hM : 1 ≤ M) (r : ZMod M) {N : ℕ} (hN : (N : ZMod M) = r) :
    N = r.val + M * progressionCount M r N := by
  have h := Nat.count_modEq_card (b := N) (by omega : 0 < M) r.val
  rw [Nat.count_eq_card_filter_range] at h
  have he : progressionCount M r N = N / M + if r.val % M < N % M then 1 else 0 := by
    rw [← h]
    unfold progressionCount
    congr 1
    exact Finset.filter_congr fun n _ => cfprm_filter_iff hM r n
  have hmod : N % M = r.val := by
    have := (cfprm_filter_iff hM r N).1 hN
    have hr : r.val < M := by
      have : NeZero M := ⟨by omega⟩
      exact ZMod.val_lt r
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hr]
  rw [he, hmod, Nat.mod_eq_of_lt (by have : NeZero M := ⟨by omega⟩; exact ZMod.val_lt r),
    if_neg (lt_irrefl _), add_zero]
  have := Nat.div_add_mod N M
  rw [hmod] at this
  omega

/-- The class sum as a sum along the progression `r + Mm`, `m < K`. -/
theorem cfprt_class_sum {α : Type} [AddCommMonoid α] {M : ℕ} (hM : 1 ≤ M) (r : ZMod M)
    (F : ℕ → α) (N : ℕ) :
    ∑ n ∈ (range N).filter (fun n : ℕ => (n : ZMod M) = r), F n =
      ∑ m ∈ range (progressionCount M r N), F (r.val + M * m) := by
  induction N with
  | zero => simp [progressionCount]
  | succ N ih =>
    rw [cfprt_count_succ, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm,
        ← cfprt_eq_of_class hM r h]
    · rw [ih, add_zero]

/-! ### The class law as a limit -/

/-- The cube integral of a function bounded by one is bounded by one. -/
theorem cfprt_norm_cube_le {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖∫ t in cTermCube ι, f t‖ ≤ 1 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cTermCube ι) (C := 1)
    (by rw [cterm_volume_cube]; exact ENNReal.one_lt_top) (fun t _ => hf t)
  rwa [cterm_volume_cube_real, mul_one] at h

theorem cfprt_law_norm_le (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {g : (Fin (dimP β) → ℝ) → ℂ}
    (hg1 : ∀ y, ‖g y‖ ≤ 1) (x : Fin (dimP β) → ℝ) : ‖cfprtLaw U g x‖ ≤ 1 :=
  cfprt_norm_cube_le fun _ => hg1 _

/-- The periodicity of the pullback `t ↦ g(x + Ut)` for integral `U`. -/
theorem cfprt_pull_periodic {ι : Type} [Fintype ι] {g : (Fin (dimP β) → ℝ) → ℂ}
    (hper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (x : Fin (dimP β) → ℝ) (U : Fin (dimP β) → ι → ℤ) (t : ι → ℝ) (z : ι → ℤ) :
    g (ctermXa (β := β) x (fun k p => (U k p : ℝ)) (t + fun i => (z i : ℝ))) =
      g (ctermXa (β := β) x (fun k p => (U k p : ℝ)) t) := by
  have : ctermXa (β := β) x (fun k p => (U k p : ℝ)) (t + fun i => (z i : ℝ)) =
      ctermXa (β := β) x (fun k p => (U k p : ℝ)) t + fun k => ((∑ p, U k p * z p : ℤ) : ℝ) := by
    funext k
    simp only [ctermXa, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    push_cast
    ring
  rw [this, hper]

/-- Paper: c:ray-tori, eq. `c:class-torus-law` (for the tables): on the input class
`v ≡ r (mod qM')`, with `x_v = v x_1`, `x_1 = (a + Uα)/M'`, the class means of `g(x_v)` tend
to the class law `∫ g(x_r + Ut) dt`, for every `ℤ^d`-periodic `g` bounded by one whose affine
pullbacks are piecewise constant. From the fixed-`H` part of Lemma `c:table-modes` (`s = 1`,
`T = 1`) with `H → ∞`. -/
theorem cfprt_class_tendsto (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m)
    {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (hpw : CFPrTAffPW g) (x₁ : Fin (dimP β) → ℝ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M M' q : ℕ} (hM' : 0 < M') (hq : 0 < q)
    (hMdef : M = q * M')
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    (r : ZMod M) :
    Tendsto (progressionMean (fun v => g (fun k => (v : ℝ) * x₁ k)) M r) atTop
      (𝓝 (cfprtLaw U g (fun k => (r.val : ℝ) * x₁ k))) := by
  classical
  have hM : 1 ≤ M := hMdef ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hq.ne' hM'.ne')
  set r₀ := r.val with hr₀
  set xr : Fin (dimP β) → ℝ := fun k => (r₀ : ℝ) * x₁ k with hxr
  set V : Fin (dimP β) → (Fin 1 × Fin (dimP β - 1)) → ℝ := fun k lp => (q : ℝ) * U k lp.2
    with hV
  set f : ℕ → (Fin 1 × Fin (dimP β - 1) → ℝ) → ℂ := fun _ θ => g (ctermXa (β := β) xr V θ)
    with hf
  -- the class point is the parameter point
  have hfid : ∀ m : ℕ, g (fun k => ((r₀ + M * m : ℕ) : ℝ) * x₁ k) =
      f 0 (cTermParam β 1 1 m) := by
    intro m
    set θ := cTermParam β 1 1 m with hθdef
    have hθ : ∀ lp : Fin 1 × Fin (dimP β - 1),
        θ lp = β ^ ((lp.2 : ℕ) + 1) * m - ⌊β ^ ((lp.2 : ℕ) + 1) * m⌋ := by
      intro lp
      have h0 : (lp.1 : ℕ) = 0 := by have := lp.1.2; omega
      simp only [hθdef, cTermParam, h0, zero_add, pow_one, Nat.cast_one, div_one]
      rfl
    set z : Fin (dimP β) → ℤ := fun k =>
      ((m * q : ℕ) : ℤ) * a k + ∑ p, ((q : ℤ) * U k p) * ⌊β ^ ((p : ℕ) + 1) * m⌋ with hz
    have hpt : (fun k => ((r₀ + M * m : ℕ) : ℝ) * x₁ k) =
        ctermXa (β := β) xr V θ + fun k => (z k : ℝ) := by
      funext k
      simp only [ctermXa, Pi.add_apply, hz, hxr, hV]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      simp only [hθ]
      have hs : ∑ p : Fin (dimP β - 1), (q : ℝ) * (U k p : ℝ) *
            ((β ^ ((p : ℕ) + 1) * m - ⌊β ^ ((p : ℕ) + 1) * m⌋)) +
          ∑ p : Fin (dimP β - 1), (((q : ℤ) * U k p : ℤ) : ℝ) * (⌊β ^ ((p : ℕ) + 1) * m⌋ : ℝ) =
          (q : ℝ) * m * ∑ p : Fin (dimP β - 1), (U k p : ℝ) * β ^ ((p : ℕ) + 1) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        push_cast
        ring
      have hM'0 : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'.ne'
      have e1 : ((M : ℕ) : ℝ) * (m : ℝ) * x₁ k =
          (q : ℝ) * m * ((a k : ℝ) + ∑ p : Fin (dimP β - 1), (U k p : ℝ) * β ^ ((p : ℕ) + 1)) := by
        rw [hrep k, hMdef]; push_cast; field_simp
      push_cast at hs ⊢
      rw [add_mul, e1]
      linear_combination (-1 : ℝ) * hs
    rw [hpt, hper]
  -- the Haar average is the class law
  have hhaar : cTermHaar (f 0) = cfprtLaw U g xr := by
    have h := cfprt_haar_affine (ι := Fin (dimP β - 1)) (s := 1)
      (fun t => g (ctermXa (β := β) xr (fun k p => (U k p : ℝ)) t))
      (cfprt_pull_periodic hper xr U) (cfprt_aesm hg1 hpw xr _) (fun _ => (q : ℤ)) 0
      (by exact_mod_cast hq.ne')
    unfold cTermHaar cfprtLaw
    rw [← h]
    congr 1
    funext θ
    simp only [hf]
    congr 1
    funext k
    simp only [ctermXa, hV]
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_one]
    push_cast
    ring
  have hHaar1 : ‖cTermHaar (f 0)‖ ≤ 1 := by rw [hhaar]; exact cfprt_law_norm_le U hg1 xr
  -- the fixed-`H` part of c:table-modes
  obtain ⟨-, -, -, Kt, -, -, -, -, hfix⟩ := cTermTableModes_holds β hP hβZ 1 le_rfl 1 le_rfl
  obtain ⟨Nf, hNf⟩ := cfprt_piecewise hpw (ι := Fin 1 × Fin (dimP β - 1)) xr V
  rw [Metric.tendsto_atTop]
  intro ε hε
  set H : ℝ := max ((Nf : ℝ) + 2) (4 * |Kt| / ε + 2) with hH
  have hH2 : 2 ≤ H := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) Nf]) (le_max_left _ _)
  have hH0 : 0 < H := by linarith
  have hHK : Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) ≤ ε / 4 := by
    have h1 : H ^ (-(6 * (1 : ℕ) : ℝ)) ≤ H⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : |Kt| * H⁻¹ ≤ ε / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hH0]
      have : 4 * |Kt| / ε + 2 ≤ H := le_max_right _ _
      rw [div_add' _ _ _ hε.ne', div_le_iff₀ hε] at this
      nlinarith [abs_nonneg Kt]
    calc Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) ≤ |Kt| * H ^ (-(6 * (1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Kt| * H⁻¹ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ ε / 4 := h2
  obtain ⟨X₀, hX₀⟩ := hfix H hH2 1 one_pos (by rw [pow_one]; exact_mod_cast (by linarith : (1:ℝ) ≤ H))
    (ε / 4) (by positivity)
  have hpwf : ∀ u < 1, CTermPiecewise (f u) (H ^ 1) := fun u _ =>
    hNf _ (by rw [pow_one]; exact le_trans (by linarith) (le_max_left _ _))
  have hf1 : ∀ u θ, ‖f u θ‖ ≤ 1 := fun _ _ => hg1 _
  -- the count tends to infinity
  set Kmin : ℝ := max X₀ (8 / ε) + 2 with hKmin
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Kmin + 1) * M)
  refine ⟨N₀, fun N hN => ?_⟩
  set Kc := progressionCount M r N with hKc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hKcb : Kmin ≤ (Kc : ℝ) := by
    have h1 := (cfprm_count_bounds hM r N).1
    have h2 : ((Kmin + 1) * M : ℝ) < N := hN₀.trans_le (by exact_mod_cast hN)
    have h3 : Kmin + 1 < (N : ℝ) / M := by rwa [lt_div_iff₀ hMr]
    linarith
  have hKc1 : 1 ≤ Kc := by
    have : (1 : ℝ) ≤ Kc := le_trans (by
      have := le_max_right X₀ (8 / ε); have : 0 < 8 / ε := by positivity
      linarith) hKcb
    exact_mod_cast this
  set J := Kc - 1 with hJ
  have hX₀K : X₀ ≤ (Kc : ℝ) := le_trans (by linarith [le_max_left X₀ (8 / ε)]) hKcb
  have hb := hX₀ (Kc : ℝ) hX₀K f hf1 hpwf .unit 1 J le_rfl (by
    rw [hJ]; exact_mod_cast Nat.sub_le Kc 1)
  simp only [Finset.sum_range_one, Nat.mod_one] at hb
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at hb
  have hu : ∀ n ∈ Finset.Icc 1 J, ((Targets.ArithmeticWeight.unit.value n : ℝ) : ℂ) = 1 := by
    intro n hn
    have : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    simp [Targets.ArithmeticWeight.value, this]
  rw [Finset.sum_congr rfl fun n hn => by rw [hu n hn, one_mul],
    Finset.sum_congr rfl hu, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at hb
  -- the class mean
  rw [dist_eq_norm]
  unfold progressionMean
  rw [cfprt_class_sum hM r, ← hKc]
  have hsplit : ∑ m ∈ range Kc, g (fun k => ((r₀ + M * m : ℕ) : ℝ) * x₁ k) =
      g xr + ∑ n ∈ Finset.Icc 1 J, f 0 (cTermParam β 1 1 n) := by
    have hK : Kc = J + 1 := by omega
    rw [hK, Finset.sum_range_succ', add_comm]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hfid, add_comm 1 m]
  rw [hsplit, ← hhaar]
  have hKc0 : (0 : ℝ) < Kc := by exact_mod_cast hKc1
  have hJc : (J : ℝ) = Kc - 1 := by rw [hJ]; push_cast [hKc1]; ring
  have key : (g xr + ∑ n ∈ Finset.Icc 1 J, f 0 (cTermParam β 1 1 n)) / (Kc : ℂ) -
      cTermHaar (f 0) = ((g xr - cTermHaar (f 0)) +
        (∑ n ∈ Finset.Icc 1 J, f 0 (cTermParam β 1 1 n) - cTermHaar (f 0) * (J : ℂ))) /
          (Kc : ℂ) := by
    have : (Kc : ℂ) ≠ 0 := by exact_mod_cast hKc0.ne'
    rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
    have hJc' : (J : ℂ) = (Kc : ℂ) - 1 := by exact_mod_cast hJc
    rw [hJc']
    ring
  rw [key, norm_div, Complex.norm_natCast, div_lt_iff₀ hKc0]
  have h1 : ‖g xr - cTermHaar (f 0)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hg1 xr, hHaar1])
  have h2 : (Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) + ε / 4) * Kc ≤ ε / 2 * Kc :=
    mul_le_mul_of_nonneg_right (by linarith) hKc0.le
  have h3 : 2 < ε / 4 * Kc := by
    have : 8 / ε < (Kc : ℝ) := lt_of_lt_of_le (by linarith [le_max_right X₀ (8 / ε)]) hKcb
    rw [div_lt_iff₀ hε] at this
    linarith
  calc ‖(g xr - cTermHaar (f 0)) +
        (∑ n ∈ Finset.Icc 1 J, f 0 (cTermParam β 1 1 n) - cTermHaar (f 0) * (J : ℂ))‖
      ≤ ‖g xr - cTermHaar (f 0)‖ +
        ‖∑ n ∈ Finset.Icc 1 J, f 0 (cTermParam β 1 1 n) - cTermHaar (f 0) * (J : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 2 + (Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) + ε / 4) * Kc := by
        refine add_le_add h1 ?_
        convert hb using 2
    _ < ε * Kc := by nlinarith

end GelfondSarnak.PisotNumeration
