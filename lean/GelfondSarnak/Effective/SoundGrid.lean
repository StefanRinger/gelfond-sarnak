import GelfondSarnak.Effective.Interface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# From the grid tests to inequalities on the whole torus

Paper: e:effective. The two grid tests of `effCheck` and the Lipschitz errors give, at every
point of the torus, `‖B_h‖_F / s ≤ G` and that the nonaveraging part of `G` is at most `1 - κ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {d : ℕ}

/-- The propositions verified by `effCheck`. -/
structure EffSChecked (σ : Substitution (Fin d)) (base : EffBase d) (c : EffCert d) : Prop where
  aux : effAux σ c.B = true
  hh : 1 ≤ c.h
  hN : 1 ≤ c.N
  hn : 1 ≤ c.n
  hg : 1 ≤ c.g
  hj : 1 ≤ c.j
  hs : 0 < c.s
  hkappa : 0 < c.kappa
  amp : ∀ t ∈ c.terms, 0 ≤ t.amp
  kind : ∀ t ∈ c.terms, effKindOK σ base c.n (c.h * c.g) t.freq t.kind = true
  perron : ∀ i : Fin d, c.s ^ (2 * c.j) ≤ (((iterateSubstitution σ (c.h * c.j) i).length : ℕ) : ℚ)
  grid : ∀ m : Fin d → Fin c.N,
    certSqrtUp (certGridSq σ c.h c.N c.P m) c.P / c.s +
        4 * ((certLipCount σ c.h : ℚ) / c.s + c.lip) / c.N ≤
      (c.terms.map fun t => t.lower c.N c.P m).sum
  mean : ∀ m : Fin d → Fin c.N,
    (c.terms.map fun t => t.meanUp c.N c.P m).sum + 4 * c.lip / c.N ≤ 1 - c.kappa

theorem effS_checked {σ : Substitution (Fin d)} {base : EffBase d} {c : EffCert d}
    (h : effCheck σ base c = true) : EffSChecked σ base c := by
  simp only [effCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, certLengths_getD]
    at h
  obtain ⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun t ht => (h9 t ht).1, fun t ht => (h9 t ht).2, h10,
    h11, h12⟩

/-! ### Terms -/

/-- The complex coefficient of a term. -/
def EffTerm.coef (t : EffTerm d) : ℂ :=
  ((t.amp : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (t.shift : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The value of a term. -/
def EffTerm.val (t : EffTerm d) (z : Fin d → FrequencyCircle) : ℝ :=
  (t.coef * torusPhase t.freq z).re

/-- The nonaveraging part of a term. -/
def EffTerm.mean (t : EffTerm d) (z : Fin d → FrequencyCircle) : ℝ :=
  effMeanPart t.kind t.coef t.freq z

theorem effS_phase_certTorus (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusPhase k (certTorus x) =
      Complex.exp (((2 * Real.pi * ∑ a, (k a : ℝ) * x a : ℝ) : ℂ) * Complex.I) := by
  change ∏ i, (fourier (k i) ((x i : ℝ) : FrequencyCircle) : ℂ) = _
  simp_rw [fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

theorem EffTerm.val_certTorus (t : EffTerm d) (x : Fin d → ℝ) :
    t.val (certTorus x) =
      t.amp * Real.cos (2 * Real.pi * (∑ a, (t.freq a : ℝ) * x a + t.shift)) := by
  rw [EffTerm.val, EffTerm.coef, effS_phase_certTorus, mul_assoc, ← Complex.exp_add,
    Complex.re_ofReal_mul]
  congr 1
  rw [← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  congr 1; ring

theorem EffTerm.coef_re (t : EffTerm d) : t.coef.re = t.amp * Real.cos (2 * Real.pi * t.shift) := by
  rw [EffTerm.coef, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem EffTerm.norm_coef (t : EffTerm d) (ht : 0 ≤ t.amp) : ‖t.coef‖ = t.amp := by
  rw [EffTerm.coef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by exact_mod_cast ht)]

theorem EffTerm.phaseAt_cast (t : EffTerm d) (N : ℕ) (m : Fin d → Fin N) :
    ((t.phaseAt N m : ℚ) : ℝ) = ∑ a, (t.freq a : ℝ) * certGridPt m a + t.shift := by
  simp only [EffTerm.phaseAt, certGridPt]
  push_cast
  rw [Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

theorem EffTerm.lower_le (t : EffTerm d) (ht : 0 ≤ t.amp) (N P : ℕ) (m : Fin d → Fin N) :
    ((t.lower N P m : ℚ) : ℝ) ≤ t.val (certTorus (certGridPt m)) := by
  rw [EffTerm.val_certTorus, ← EffTerm.phaseAt_cast, EffTerm.lower]
  have h := cos_le_certCosUp (t.phaseAt N m + 1 / 2) P
  have e : 2 * Real.pi * ((t.phaseAt N m + 1 / 2 : ℚ) : ℝ) =
      2 * Real.pi * (t.phaseAt N m : ℝ) + Real.pi := by push_cast; ring
  rw [e, Real.cos_add_pi] at h
  have ht' : (0 : ℝ) ≤ t.amp := by exact_mod_cast ht
  push_cast at h ⊢
  nlinarith

theorem EffTerm.le_meanUp (t : EffTerm d) (ht : 0 ≤ t.amp) (N P : ℕ) (m : Fin d → Fin N) :
    t.mean (certTorus (certGridPt m)) ≤ ((t.meanUp N P m : ℚ) : ℝ) := by
  have ht' : (0 : ℝ) ≤ t.amp := by exact_mod_cast ht
  rw [EffTerm.mean, EffTerm.meanUp]
  rcases t.kind with _ | b | _ | b
  · change t.val _ ≤ ((t.amp * certCosUp (t.phaseAt N m) P : ℚ) : ℝ)
    rw [EffTerm.val_certTorus, ← EffTerm.phaseAt_cast]
    push_cast
    exact mul_le_mul_of_nonneg_left (cos_le_certCosUp _ P) ht'
  · change t.coef.re ≤ ((t.amp * certCosUp t.shift P : ℚ) : ℝ)
    rw [EffTerm.coef_re]
    push_cast
    exact mul_le_mul_of_nonneg_left (cos_le_certCosUp _ P) ht'
  · simp [effMeanPart]
  · simp [effMeanPart]

/-- The integer `|k|₁`. -/
def EffTerm.size (t : EffTerm d) : ℕ := ∑ a, (t.freq a).natAbs

theorem EffTerm.val_lipschitz (t : EffTerm d) (ht : 0 ≤ t.amp) (x y : Fin d → ℝ) (δ : ℝ)
    (hδ : ∀ a, |x a - y a| ≤ δ) :
    |t.val (certTorus x) - t.val (certTorus y)| ≤ 2 * Real.pi * (t.amp * t.size) * δ := by
  have ht' : (0 : ℝ) ≤ t.amp := by exact_mod_cast ht
  rw [EffTerm.val_certTorus, EffTerm.val_certTorus, ← mul_sub, abs_mul, abs_of_nonneg ht']
  have h1 : |Real.cos (2 * Real.pi * (∑ a, (t.freq a : ℝ) * x a + t.shift)) -
      Real.cos (2 * Real.pi * (∑ a, (t.freq a : ℝ) * y a + t.shift))| ≤
        2 * Real.pi * (t.size * δ) := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [EffTerm.size]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_sub, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (hδ a) (abs_nonneg _)
  calc (t.amp : ℝ) * _ ≤ t.amp * (2 * Real.pi * (t.size * δ)) := mul_le_mul_of_nonneg_left h1 ht'
    _ = _ := by ring

theorem EffTerm.mean_lipschitz (t : EffTerm d) (ht : 0 ≤ t.amp) (x y : Fin d → ℝ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : ∀ a, |x a - y a| ≤ δ) :
    |t.mean (certTorus x) - t.mean (certTorus y)| ≤ 2 * Real.pi * (t.amp * t.size) * δ := by
  have ht' : (0 : ℝ) ≤ t.amp := by exact_mod_cast ht
  have h0 : 0 ≤ 2 * Real.pi * ((t.amp : ℝ) * t.size) * δ := by positivity
  rw [EffTerm.mean, EffTerm.mean]
  rcases t.kind with _ | b | _ | b
  · exact t.val_lipschitz ht x y δ hδ
  all_goals simpa [effMeanPart] using h0

/-! ### Grid approximation of points -/

theorem effS_near_one (N : ℕ) (hN : 1 ≤ N) (z : FrequencyCircle) :
    ∃ (x y : ℝ) (m : Fin N), ((x : ℝ) : FrequencyCircle) = z ∧
      ((y : ℝ) : FrequencyCircle) = ((((m : ℕ) : ℝ) / N : ℝ) : FrequencyCircle) ∧
      |x - y| ≤ 1 / (2 * N) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNz : (N : ℤ) ≠ 0 := by omega
  set j : ℤ := round (N * x)
  have hm0 : 0 ≤ j % N := Int.emod_nonneg _ hNz
  have hm1 : j % N < N := Int.emod_lt_of_pos _ (by omega)
  refine ⟨x, j / N, ⟨(j % N).toNat, by omega⟩, rfl, ?_, ?_⟩
  · have e : ((j : ℝ) / N) = (((j % N).toNat : ℕ) : ℝ) / N + ((j / N : ℤ) : ℝ) := by
      have h1 : (((j % N).toNat : ℕ) : ℝ) = ((j % N : ℤ) : ℝ) := by
        exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hm0)
      have h2 : (j : ℝ) = ((j % N : ℤ) : ℝ) + N * ((j / N : ℤ) : ℝ) := by
        exact_mod_cast (Int.emod_add_mul_ediv j N).symm
      rw [h1]; field_simp; linarith
    rw [e, AddCircle.coe_add]
    have : ((((j / N : ℤ) : ℝ)) : FrequencyCircle) = 0 := by
      have := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := ((j / N : ℤ) : ℝ)))
      rw [this]; exact ⟨j / N, by simp⟩
    rw [this, add_zero]
  · have h := abs_sub_round (N * x)
    have e : x - (j : ℝ) / N = (N * x - j) / N := by field_simp
    rw [e, abs_div, abs_of_pos hN0, div_le_div_iff₀ hN0 (by positivity)]
    have : |(N : ℝ) * x - j| ≤ 1 / 2 := h
    nlinarith

theorem effS_near (N : ℕ) (hN : 1 ≤ N) (z : Fin d → FrequencyCircle) :
    ∃ (x y : Fin d → ℝ) (m : Fin d → Fin N), certTorus x = z ∧
      certTorus y = certTorus (certGridPt m) ∧ ∀ a, |x a - y a| ≤ 1 / (2 * N) := by
  choose x y m h1 h2 h3 using fun a => effS_near_one N hN (z a)
  exact ⟨x, y, m, funext h1, funext h2, h3⟩

/-! ### The two inequalities on the torus -/

theorem effS_listCast {ι : Type*} (L : List ι) (f : ι → ℚ) :
    (((L.map f).sum : ℚ) : ℝ) = (L.map fun x => (f x : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem EffCert.lip_cast (c : EffCert d) :
    ((c.lip : ℚ) : ℝ) = (c.terms.map fun t => (t.amp : ℝ) * t.size).sum := by
  rw [EffCert.lip, effS_listCast]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  push_cast [EffTerm.size]; rfl

theorem effS_list_lipschitz (L : List (EffTerm d)) (f : EffTerm d → (Fin d → FrequencyCircle) → ℝ)
    (x y : Fin d → ℝ) (δ : ℝ)
    (h : ∀ t ∈ L, |f t (certTorus x) - f t (certTorus y)| ≤
      2 * Real.pi * (t.amp * t.size) * δ) :
    |(L.map fun t => f t (certTorus x)).sum - (L.map fun t => f t (certTorus y)).sum| ≤
      2 * Real.pi * (L.map fun t => (t.amp : ℝ) * t.size).sum * δ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, List.sum_cons]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith

variable {σ : Substitution (Fin d)} {base : EffBase d} {c : EffCert d}

theorem EffSChecked.lip_nonneg (h : EffSChecked σ base c) : (0 : ℝ) ≤ c.lip := by
  rw [EffCert.lip_cast]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have : (0 : ℝ) ≤ t.amp := by exact_mod_cast h.amp t ht
  positivity

theorem effS_error (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (hL : 0 ≤ L) :
    2 * Real.pi * L * (1 / (2 * N)) ≤ 4 * L / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show 2 * Real.pi * L * (1 / (2 * N)) = Real.pi * L / N by field_simp]
  gcongr
  exact Real.pi_le_four

/-- Paper: e:effective. The majorant dominates the normalized norm everywhere. -/
theorem EffSChecked.majorant (h : EffSChecked σ base c) (z : Fin d → FrequencyCircle) :
    frobeniusNorm (additiveFourierProduct σ c.h z) / c.s ≤ (c.terms.map fun t => t.val z).sum := by
  obtain ⟨x, y, m, rfl, hy, hxy⟩ := effS_near c.N h.hN z
  have hs : (0 : ℝ) < c.s := by exact_mod_cast h.hs
  have h1 := certFrob_lipschitz σ c.h x y _ hxy
  have h2 := certFrob_grid_le σ c.h c.N c.P m
  rw [← hy] at h2
  have h3 := (abs_le.mp (effS_list_lipschitz c.terms EffTerm.val x y _
    fun t ht => t.val_lipschitz (h.amp t ht) x y _ hxy)).1
  rw [← EffCert.lip_cast] at h3
  have h4 : (((c.terms.map fun t => t.lower c.N c.P m).sum : ℚ) : ℝ) ≤
      (c.terms.map fun t => t.val (certTorus y)).sum := by
    rw [effS_listCast, hy]
    exact List.sum_le_sum fun t ht => t.lower_le (h.amp t ht) _ _ m
  have h5 := (Rat.cast_le (K := ℝ)).mpr (h.grid m)
  push_cast at h5
  have e1 := effS_error c.N h.hN _ h.lip_nonneg
  have e2 := effS_error c.N h.hN (certLipCount σ c.h : ℝ) (Nat.cast_nonneg _)
  have h6 : frobeniusNorm (additiveFourierProduct σ c.h (certTorus x)) / c.s ≤
      (certSqrtUp (certGridSq σ c.h c.N c.P m) c.P : ℝ) / c.s +
        4 * (certLipCount σ c.h : ℝ) / c.N / c.s := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have h7 : 4 * ((certLipCount σ c.h : ℝ) / c.s + c.lip) / c.N =
      4 * (certLipCount σ c.h : ℝ) / c.N / c.s + 4 * c.lip / c.N := by ring
  rw [h7] at h5
  push_cast at h4
  linarith

/-- Paper: e:effective. The nonaveraging part of the majorant is at most `1 - κ` everywhere. -/
theorem EffSChecked.meanBound (h : EffSChecked σ base c) (z : Fin d → FrequencyCircle) :
    (c.terms.map fun t => t.mean z).sum ≤ 1 - c.kappa := by
  obtain ⟨x, y, m, rfl, hy, hxy⟩ := effS_near c.N h.hN z
  have h3 := (abs_le.mp (effS_list_lipschitz c.terms EffTerm.mean x y _
    fun t ht => t.mean_lipschitz (h.amp t ht) x y _ (by positivity) hxy)).2
  rw [← EffCert.lip_cast] at h3
  have h4 : (c.terms.map fun t => t.mean (certTorus y)).sum ≤
      (((c.terms.map fun t => t.meanUp c.N c.P m).sum : ℚ) : ℝ) := by
    rw [effS_listCast, hy]
    exact List.sum_le_sum fun t ht => t.le_meanUp (h.amp t ht) _ _ m
  have h5 := (Rat.cast_le (K := ℝ)).mpr (h.mean m)
  push_cast at h5 h4
  have e1 := effS_error c.N h.hN _ h.lip_nonneg
  linarith

end GelfondSarnak.Spectral
