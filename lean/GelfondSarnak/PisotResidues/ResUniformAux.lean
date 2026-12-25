import GelfondSarnak.PisotResidues.ResGenLimits
import GelfondSarnak.PisotResidues.TorusShift

/-!
# Tools for the uniformity of the linear integer law

Paper, proof of Proposition `c:pisot-resonance`, last assertion: "For the last assertion the
one-position integer model is Haar on the closure of `{p_R(n/D) : n ∈ ℤ}`. [...] It is therefore
invariant under translation by `(1,1')/D` modulo `𝓛`." and Proposition `c:rank-resonance`
("translation with `a = 1` preserves the model law").

* `ru_shift_solve`: for `α ∈ ℤ^d`, `α/D = Uy + (a/M)·Tr(cβ^R a_α)` for some real `y`
  (the trace-free case is `ts_shift_solve`);
* `ru_torus_shift`: for `P(n) = n` the translation of the cover by `e₀/D` is a change of the
  class `u ↦ u + δ (mod T)` together with a translation of the common-torus parameter;
* `ru_sum_shift`: the class change is a bijection of `range T`;
* `ru_haar_cmp`: comparison of Haar averages of periodic functions under a translation;
* `ru_limit_X`, `ru_limit_w`: elementary limit arguments.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset MeasureTheory Filter Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The translation `e₀/D` of the cover -/

/-- Paper: c:rank-resonance (proof), extended. For every `α ∈ ℤ^d`, with `a_α = ∑_k α_kβ^k`,
`α/D = Uy + (a/M)Tr(cβ^R a_α)` for some real vector `y`, where `p_R(1/(cD)) = (a + Uα')/M` is
the representation of Lemma `c:ray-tori`. (After `ts_shift_solve`, without the trace
condition.) -/
theorem ru_shift_solve (hβ0 : β ≠ 0) (c : Fld β) (hc : (c : ℝ) ≠ 0) {D M R : ℕ} (hD : 0 < D)
    (hM : 0 < M) (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (hrep : ∀ k, physPoint β (-((1 / (c : ℝ)) / ((D : ℝ) * β ^ R))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (M : ℕ))
    (α : Fin (dimP β) → ℤ) :
    ∃ y : Fin (dimP β - 1) → ℝ, ∀ k, ∑ p, (U k p : ℝ) * y p =
      (α k : ℝ) / D + (a k : ℝ) / M *
        ((Algebra.trace ℚ (Fld β) (c * gen β ^ R * ofCoords β α) : ℚ) : ℝ) := by
  have hgen : gen β ≠ 0 := fun h => hβ0 (by rw [← coe_gen β, h]; rfl)
  have hc' : c ≠ 0 := fun h => hc (by rw [h]; rfl)
  have hD' : (D : Fld β) ≠ 0 := by exact_mod_cast hD.ne'
  have hM' : (M : Fld β) ≠ 0 := by exact_mod_cast hM.ne'
  set μ : Fld β := -(M : Fld β) / (c * D * gen β ^ R) with hμ
  have hμ0 : μ ≠ 0 := by
    rw [hμ]
    exact div_ne_zero (neg_ne_zero.2 hM') (mul_ne_zero (mul_ne_zero hc' hD') (pow_ne_zero _ hgen))
  have hμk : ∀ k, μ * dualB β k = (a k : Fld β) + ∑ p, (U k p : Fld β) * gen β ^ ((p : ℕ) + 1) := by
    intro k
    apply Subtype.ext
    have h := hrep k
    unfold physPoint Pisot.eta at h
    have hβR : β ^ R ≠ 0 := pow_ne_zero _ hβ0
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [hμ]
    push_cast
    simp only [coe_gen]
    rw [eq_div_iff hMr] at h
    rw [← h]
    field_simp
  set w : Fld β := ofCoords β α / (D * μ) with hw
  have htrw : Algebra.trace ℚ (Fld β) w =
      (-(1 / (M : ℚ))) * Algebra.trace ℚ (Fld β) (c * gen β ^ R * ofCoords β α) := by
    have e : w = (-(1 / (M : ℚ))) • (c * gen β ^ R * ofCoords β α) := by
      rw [Rat.smul_def, hw, hμ]
      push_cast
      field_simp
    rw [e, map_smul, smul_eq_mul]
  refine ⟨fun p => ((Algebra.trace ℚ (Fld β) (gen β ^ ((p : ℕ) + 1) * w) : ℚ) : ℝ), fun k => ?_⟩
  have key : ∑ p, (U k p : ℚ) * Algebra.trace ℚ (Fld β) (gen β ^ ((p : ℕ) + 1) * w) =
      (α k : ℚ) / D + (a k : ℚ) / M * Algebra.trace ℚ (Fld β) (c * gen β ^ R * ofCoords β α) := by
    have h1 : Algebra.trace ℚ (Fld β) (μ * dualB β k * w) =
        (a k : ℚ) * Algebra.trace ℚ (Fld β) w +
          ∑ p, (U k p : ℚ) * Algebra.trace ℚ (Fld β) (gen β ^ ((p : ℕ) + 1) * w) := by
      rw [hμk, add_mul, map_add, ts_trace_intCast_mul, Finset.sum_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_assoc, ts_trace_intCast_mul]
    have h2 : μ * dualB β k * w = (1 / (D : ℚ)) • (dualB β k * ofCoords β α) := by
      rw [Rat.smul_def, hw]
      push_cast
      field_simp
    rw [h2, map_smul, ts_trace_dualB_ofCoords, smul_eq_mul, htrw] at h1
    linear_combination -h1
  have := congrArg (fun q : ℚ => (q : ℝ)) key
  push_cast at this
  exact this

/-- The first unit vector `e₀` (the coordinates of `1 ∈ 𝒪`). -/
def ruE0 (β : ℝ) [Fact (IsIntegral ℤ β)] : Fin (dimP β) → ℤ := fun k => if (k : ℕ) = 0 then 1 else 0

theorem ru_dimP_pos : 0 < dimP β := by
  rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)

theorem ru_E0_sum : ∑ k, ruE0 β k = 1 := by
  rw [Finset.sum_eq_single (⟨0, ru_dimP_pos⟩ : Fin (dimP β))]
  · simp [ruE0]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [ruE0, this]
  · simp

theorem ru_ofCoords_E0 : ofCoords β (ruE0 β) = 1 := by
  unfold ofCoords
  rw [Finset.sum_eq_single (⟨0, ru_dimP_pos⟩ : Fin (dimP β))]
  · simp [ruE0]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [ruE0, this]
  · simp

/-- The trace `Tr(β^R)` is an integer. -/
theorem ru_trace_pow_int (R : ℕ) : ∃ G : ℤ, Algebra.trace ℚ (Fld β) (1 * gen β ^ R) = G := by
  have hi : IsIntegral ℤ (1 * gen β ^ R) := by
    rw [one_mul]; exact (isIntegral_gen).pow R
  have ht := Algebra.isIntegral_trace (L := ℚ) hi
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 ht
  exact ⟨y, by rw [← hy]; simp⟩

/-! ### The linear polynomial `P(n) = n` -/

theorem ru_X_int : IntegerValued (Polynomial.X : Polynomial ℚ) := fun n => ⟨n, by simp⟩

theorem ru_X_deg : (Polynomial.X : Polynomial ℚ).natDegree = 1 := Polynomial.natDegree_X

theorem ru_X_lead : 0 < (Polynomial.X : Polynomial ℚ).leadingCoeff := by simp

theorem ru_X_eval (n : ℕ) : intEval (Polynomial.X : Polynomial ℚ) n = n := by
  simp [intEval]

theorem ru_X_row (l : Fin (Polynomial.X : Polynomial ℚ).natDegree) :
    resRowA (Polynomial.X : Polynomial ℚ) 0 l = 1 := by
  have hl : (l : ℕ) = 0 := by
    have : (l : ℕ) < 1 := lt_of_lt_of_eq l.2 ru_X_deg
    omega
  unfold resRowA COst.rowCoeff
  rw [hl, ru_X_deg]
  simp

theorem ru_X_T (D₀ Cβc R : ℕ) :
    resT β (Polynomial.X : Polynomial ℚ).natDegree D₀ Cβc R = resM β D₀ Cβc R := by
  unfold resT; rw [ru_X_deg]; simp

/-- The class shift `δ ≡ −G (mod T)`. -/
def ruDelta (T : ℕ) (G : ℤ) : ℕ := ((-G) % (T : ℤ)).toNat

theorem ru_delta_dvd {T : ℕ} (hT : 0 < T) (G : ℤ) (u : ℕ) :
    ∃ m : ℤ, (((u + ruDelta T G) % T : ℕ) : ℤ) - u + G = T * m := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have h0 : 0 ≤ (-G) % (T : ℤ) := Int.emod_nonneg _ hT'.ne'
  have e1 : ((ruDelta T G : ℕ) : ℤ) = (-G) % (T : ℤ) := by
    unfold ruDelta; exact Int.toNat_of_nonneg h0
  have e2 : (((u + ruDelta T G) % T : ℕ) : ℤ) = ((u : ℤ) + (-G) % T) % T := by
    push_cast; rw [e1]
  refine ⟨-((-G) / (T : ℤ)) - ((u : ℤ) + (-G) % T) / T, ?_⟩
  rw [e2]
  have h3 := Int.emod_def ((u : ℤ) + (-G) % T) T
  have h4 := Int.emod_def (-G) T
  rw [h3]
  linear_combination h4

/-- The class change `u ↦ u + δ (mod T)` is a bijection of `range T`. -/
theorem ru_sum_shift {T : ℕ} (hT : 0 < T) (δ : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ range T, f ((u + δ) % T) = ∑ u ∈ range T, f u := by
  have hinv1 : ∀ u < T, ((u + δ) % T + (T - δ % T)) % T = u := by
    intro u hu
    have h1 : δ % T ≤ T := (Nat.mod_lt _ hT).le
    have h2 := Nat.div_add_mod δ T
    calc ((u + δ) % T + (T - δ % T)) % T = (u + δ + (T - δ % T)) % T := Nat.mod_add_mod _ _ _
      _ = (u + T * (δ / T + 1)) % T := by
          congr 1
          rw [mul_add, mul_one]
          generalize T * (δ / T) = A at h2 ⊢
          generalize δ % T = B at h1 h2 ⊢
          omega
      _ = u % T := Nat.add_mul_mod_self_left _ _ _
      _ = u := Nat.mod_eq_of_lt hu
  have hinv2 : ∀ u < T, ((u + (T - δ % T)) % T + δ) % T = u := by
    intro u hu
    have h1 : δ % T ≤ T := (Nat.mod_lt _ hT).le
    have h2 := Nat.div_add_mod δ T
    calc ((u + (T - δ % T)) % T + δ) % T = (u + (T - δ % T) + δ) % T := Nat.mod_add_mod _ _ _
      _ = (u + T * (δ / T + 1)) % T := by
          congr 1
          rw [mul_add, mul_one]
          generalize T * (δ / T) = A at h2 ⊢
          generalize δ % T = B at h1 h2 ⊢
          omega
      _ = u % T := Nat.add_mul_mod_self_left _ _ _
      _ = u := Nat.mod_eq_of_lt hu
  refine Finset.sum_nbij' (fun u => (u + δ) % T) (fun u => (u + (T - δ % T)) % T) ?_ ?_ ?_ ?_ ?_
  · intro u _; exact mem_range.2 (Nat.mod_lt _ hT)
  · intro u _; exact mem_range.2 (Nat.mod_lt _ hT)
  · intro u hu; exact hinv1 u (mem_range.1 hu)
  · intro u hu; exact hinv2 u (mem_range.1 hu)
  · intro u _; rfl

/-- For `P(n) = n` the translation of the cover by `e₀/D₀` is the class change `u ↦ u + δ`
together with a translation of the parameter, up to an integer vector. -/
theorem ru_torus_shift (hβ0 : β ≠ 0) (c : Fld β) (hc : (c : ℝ) ≠ 0) {D₀ Cβc R : ℕ}
    (hD : 0 < D₀) (hM : 0 < resM β D₀ Cβc R) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (hrep : ResRep β (c : ℝ) D₀ Cβc R a U) (G : ℤ)
    (hG : Algebra.trace ℚ (Fld β) (c * gen β ^ R) = G) (vj : ℤ) :
    ∃ τ : Fin (Polynomial.X : Polynomial ℚ).natDegree × Fin (dimP β - 1) → ℝ,
      ∀ (u : ℕ) (vb : ℤ) (t : Fin (Polynomial.X : Polynomial ℚ).natDegree × Fin (dimP β - 1) → ℝ),
        ∃ z : Fin (dimP β) → ℤ,
          cTermTorusPt a U (resM β D₀ Cβc R)
              ((((u + ruDelta (resM β D₀ Cβc R) G) % resM β D₀ Cβc R : ℕ) : ℤ) + vb) vj
              (resRowA (Polynomial.X : Polynomial ℚ) 0) (t + τ) =
            cTermTorusPt a U (resM β D₀ Cβc R) ((u : ℤ) + vb) vj
              (resRowA (Polynomial.X : Polynomial ℚ) 0) t + resShiftVec D₀ (ruE0 β) +
              fun k => (z k : ℝ) := by
  set M := resM β D₀ Cβc R with hMdef
  obtain ⟨y, hy⟩ := ru_shift_solve hβ0 c hc hD hM a U hrep (ruE0 β)
  rw [ru_ofCoords_E0, mul_one, hG] at hy
  have hl₀ : 0 < (Polynomial.X : Polynomial ℚ).natDegree := by rw [ru_X_deg]; omega
  set l₀ : Fin (Polynomial.X : Polynomial ℚ).natDegree := ⟨0, hl₀⟩
  have hA : resRowA (Polynomial.X : Polynomial ℚ) 0 l₀ ≠ 0 := by rw [ru_X_row]; omega
  refine ⟨tsShiftParam (resRowA (Polynomial.X : Polynomial ℚ) 0) l₀ y, fun u vb t => ?_⟩
  obtain ⟨m, hm⟩ := ru_delta_dvd hM G u
  refine ⟨fun k => a k * m, ?_⟩
  rw [ts_torus_shift _ _ _ _ _ _ _ hA]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set q : ℤ := (((u + ruDelta M G) % M : ℕ) : ℤ) with hq
  have hmR : (q : ℝ) = (u : ℝ) - G + M * m := by
    have := congrArg (fun q : ℤ => (q : ℝ)) hm
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    linarith
  funext k
  simp only [cTermTorusPt, Pi.add_apply, resShiftVec]
  rw [hy k]
  push_cast
  rw [hmR]
  field_simp
  ring

/-! ### Haar averages under a translation -/

section Haar

variable {ι : Type} [Fintype ι]

/-- Paper: c:pisot-resonance (proof). Comparison of the Haar averages of two `ℤ^ι`-periodic
functions bounded by `1` which agree after a translation off the zero set of `φ`. -/
theorem ru_haar_cmp (h₁ h₂ φ : (ι → ℝ) → ℂ) (τ : ι → ℝ)
    (hper₁ : ∀ (t : ι → ℝ) (z : ι → ℤ), h₁ (t + fun i => (z i : ℝ)) = h₁ t)
    (hper₂ : ∀ (t : ι → ℝ) (z : ι → ℤ), h₂ (t + fun i => (z i : ℝ)) = h₂ t)
    (hperφ : ∀ (t : ι → ℝ) (z : ι → ℤ), φ (t + fun i => (z i : ℝ)) = φ t)
    (hm₁ : AEStronglyMeasurable h₁ (volume.restrict (cTermCube ι)))
    (hm₂ : AEStronglyMeasurable h₂ (volume.restrict (cTermCube ι)))
    (hmφ : AEStronglyMeasurable φ (volume.restrict (cTermCube ι)))
    (hb₁ : ∀ t, ‖h₁ t‖ ≤ 1) (hb₂ : ∀ t, ‖h₂ t‖ ≤ 1) (hbφ : ∀ t, ‖φ t‖ ≤ 1)
    (hpt : ∀ t, ‖h₁ (t + τ) - h₂ t‖ ≤ 1 - (φ t).re) :
    ‖cTermHaar h₁ - cTermHaar h₂‖ ≤ 1 - (cTermHaar φ).re := by
  unfold cTermHaar
  rw [cfprt_cube_eq_torus h₁ hper₁ hm₁, cfprt_cube_eq_torus h₂ hper₂ hm₂,
    cfprt_cube_eq_torus φ hperφ hmφ]
  set H₁ : UnitAddTorus ι → ℂ := fun y => h₁ (cfprtSec y) with hH₁
  set H₂ : UnitAddTorus ι → ℂ := fun y => h₂ (cfprtSec y) with hH₂
  set Φ : UnitAddTorus ι → ℂ := fun y => φ (cfprtSec y) with hΦ
  have hint : ∀ (h : (ι → ℝ) → ℂ), AEStronglyMeasurable h (volume.restrict (cTermCube ι)) →
      (∀ t, ‖h t‖ ≤ 1) → Integrable (fun y : UnitAddTorus ι => h (cfprtSec y)) := by
    intro h hm hb
    exact (integrable_const (1 : ℝ)).mono' (hm.comp_measurePreserving cfprt_sec_mp)
      (Filter.Eventually.of_forall fun y => hb _)
  have hI₁ := hint h₁ hm₁ hb₁
  have hI₂ := hint h₂ hm₂ hb₂
  have hIΦ := hint φ hmφ hbφ
  have hshift : ∀ y, H₁ (y + ctermProj τ) = h₁ (cfprtSec y + τ) := by
    intro y
    have e : y + ctermProj τ = ctermProj (cfprtSec y + τ) := by rw [ts_proj_add, ts_proj_sec]
    simp only [hH₁]
    rw [e, cfprt_descend_eq h₁ hper₁]
  have h1 : ∫ y, H₁ y = ∫ y, H₁ (y + ctermProj τ) := (integral_add_right_eq_self H₁ _).symm
  have hI₁' : Integrable fun y => H₁ (y + ctermProj τ) := hI₁.comp_add_right _
  rw [h1, ← integral_sub hI₁' hI₂]
  have hre : Integrable fun y : UnitAddTorus ι => (Φ y).re := hIΦ.re
  have hg : Integrable fun y : UnitAddTorus ι => 1 - (Φ y).re :=
    (integrable_const (1 : ℝ)).sub hre
  calc ‖∫ y, (H₁ (y + ctermProj τ) - H₂ y)‖ ≤ ∫ y, (1 - (Φ y).re) := by
        refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun y => ?_)
        rw [hshift]
        exact hpt _
    _ = 1 - (∫ y, Φ y).re := by
        rw [integral_sub (integrable_const _) hre, integral_const, smul_eq_mul, mul_one,
          probReal_univ]
        congr 1
        exact integral_re hIΦ

end Haar

/-! ### Elementary limits -/

theorem ru_limit_X {A K c : ℝ} (hc : 0 < c)
    (h : ∀ X : ℝ, 2 ≤ X → (⌊X⌋₊ : ℝ) * |A| ≤ K * X ^ (1 - c)) : A = 0 := by
  have hb : ∀ X : ℝ, 2 ≤ X → |A| ≤ 2 * K * X ^ (-c) := by
    intro X hX
    have hX0 : 0 < X := by linarith
    have hfl : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one X
      linarith
    have hfl0 : 0 < (⌊X⌋₊ : ℝ) := by linarith
    have e : X ^ (1 - c) = X * X ^ (-c) := by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    have h1 := h X hX
    have hK : 0 ≤ K * X ^ (1 - c) := (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg A)).trans h1
    have hXc : 0 < X ^ (-c) := Real.rpow_pos_of_pos hX0 _
    have hK' : 0 ≤ K := by
      rw [e] at hK
      by_contra hneg
      push Not at hneg
      have : K * (X * X ^ (-c)) < 0 := mul_neg_of_neg_of_pos hneg (mul_pos hX0 hXc)
      linarith
    rw [e] at h1
    have h2 : X / 2 * |A| ≤ K * (X * X ^ (-c)) :=
      (mul_le_mul_of_nonneg_right hfl (abs_nonneg A)).trans h1
    nlinarith
  have ht : Tendsto (fun X : ℝ => 2 * K * X ^ (-c)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hc).const_mul (2 * K)
    simpa using this
  have hle : |A| ≤ 0 := ge_of_tendsto ht (eventually_atTop.2 ⟨2, fun X hX => hb X hX⟩)
  exact abs_nonpos_iff.1 hle

theorem ru_limit_w (hβ : 1 < β) {Δ K₁ K₂ e₁ e₂ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (W : ℕ)
    (h : ∀ w : ℕ, W ≤ w → Δ ≤ K₁ * (β ^ w) ^ (-e₁) + K₂ * (β ^ w) ^ (-e₂)) : Δ ≤ 0 := by
  have hpow : Tendsto (fun w : ℕ => (β ^ w : ℝ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hβ
  have t1 := ((tendsto_rpow_neg_atTop he₁).comp hpow).const_mul K₁
  have t2 := ((tendsto_rpow_neg_atTop he₂).comp hpow).const_mul K₂
  have ht := t1.add t2
  simp only [mul_zero, add_zero] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨W, fun w hw => h w hw⟩)

end GelfondSarnak.PisotResidues
