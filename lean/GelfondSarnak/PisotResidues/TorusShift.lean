import GelfondSarnak.PisotResidues.RankAgree
import GelfondSarnak.PisotNumeration.CFPrTHaar

/-!
# Translations of the common torus and vanishing Haar averages

Paper, proof of Proposition `c:rank-resonance`: "For a frequency `κ (mod D)`, if
`κ(G_i − 1) ≢ 0 (mod D)` for some `1 ≤ i < d`, put `a = γ₀^R(β^i − G_i)`. Then
`Tr(cβ^R a) = 0`, while `ev(a) ≡ (−f₀)^R(1 − G_i) (mod D)`. [...] As `−f₀` is a unit, the Haar
average of `e(κZ^G_w/D)` vanishes."

* `ts_haar_zero`: a periodic function on the cube with `h(t + σ) = λh(t)`, `λ ≠ 1`, has Haar
  average zero;
* `ts_piecewise_aesm`: functions constant off finitely many hyperplanes are measurable on the
  cube;
* `ts_shift_solve`: if `Tr(cβ^R a) = 0` for `a ∈ ℤ[β]` with coordinates `α`, the translation
  `x ↦ x + α/D` of the cover is realized by a translation of the common-torus parameter
  (`ts_torus_shift`);
* `ts_resonant_vec`: the element `a = γ₀^R(β^i − G_i)`;
* `resChar`: the additive character `ζ ↦ e(κζ/g)` of `ℤ/D`, `g ∣ D`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset MeasureTheory Polynomial

/-! ### Haar averages of eigenfunctions of a translation -/

section Haar

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem ts_proj_sec (y : UnitAddTorus ι) : ctermProj (cfprtSec y) = y := by
  funext i
  simp only [ctermProj, cfprtSec]
  exact AddCircle.coe_equivIco

omit [Fintype ι] in
theorem ts_proj_add (t σ : ι → ℝ) : ctermProj (t + σ) = ctermProj t + ctermProj σ := by
  funext i
  simp only [ctermProj, Pi.add_apply]
  rfl

/-- Paper: c:rank-resonance (proof). A `ℤ^ι`-periodic function on the cube which is an
eigenfunction `h(t + σ) = λh(t)` of a translation with eigenvalue `λ ≠ 1` has Haar average
zero. -/
theorem ts_haar_zero (h : (ι → ℝ) → ℂ)
    (hper : ∀ (t : ι → ℝ) (z : ι → ℤ), h (t + fun i => (z i : ℝ)) = h t)
    (hmeas : AEStronglyMeasurable h (volume.restrict (cTermCube ι))) (σ : ι → ℝ) (lam : ℂ)
    (hlam : lam ≠ 1) (hshift : ∀ t, h (t + σ) = lam * h t) : cTermHaar h = 0 := by
  unfold cTermHaar
  rw [cfprt_cube_eq_torus h hper hmeas]
  set H : UnitAddTorus ι → ℂ := fun y => h (cfprtSec y) with hHdef
  have hH : ∀ y, H (y + ctermProj σ) = lam * H y := by
    intro y
    have e : y + ctermProj σ = ctermProj (cfprtSec y + σ) := by rw [ts_proj_add, ts_proj_sec]
    simp only [hHdef]
    rw [e, cfprt_descend_eq h hper, hshift]
  have h1 : ∫ y, H y = lam * ∫ y, H y := by
    calc ∫ y, H y = ∫ y, H (y + ctermProj σ) := (integral_add_right_eq_self H _).symm
      _ = ∫ y, lam * H y := integral_congr_ae (Filter.Eventually.of_forall hH)
      _ = lam * ∫ y, H y := integral_const_mul lam _
  have h2 : (1 - lam) * ∫ y, H y = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3).symm hlam
  · exact h3

open Classical in
/-- A function on the cube which is constant off finitely many hyperplanes is measurable on
the cube. -/
theorem ts_piecewise_aesm {f : (ι → ℝ) → ℂ} {N : ℝ} (hf : CTermPiecewise f N) :
    AEStronglyMeasurable f (volume.restrict (cTermCube ι)) := by
  obtain ⟨F, -, -, hconst⟩ := hf
  set sig : (ι → ℝ) → F → SignType :=
    fun t p => SignType.sign (∑ k, p.1.1 k * t k + p.1.2) with hsig
  set val : (F → SignType) → ℂ :=
    fun s => if h : ∃ t ∈ cTermCube ι, sig t = s then f h.choose else 0 with hval
  set g : (ι → ℝ) → ℂ := fun t => ∑ s : F → SignType, if sig t = s then val s else 0 with hg
  have hgf : ∀ t ∈ cTermCube ι, g t = f t := by
    intro t ht
    simp only [hg]
    rw [Finset.sum_ite_eq univ (sig t) val, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _))]
    have hex : ∃ t' ∈ cTermCube ι, sig t' = sig t := ⟨t, ht, rfl⟩
    simp only [hval]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hc := hex.choose_spec
    exact hconst _ hc.1 _ ht fun p hp => congrFun hc.2 ⟨p, hp⟩
  have hset : ∀ s : F → SignType, MeasurableSet {t | sig t = s} := by
    intro s
    have e : {t | sig t = s} =
        ⋂ p : F, {t | SignType.sign (∑ k, p.1.1 k * t k + p.1.2) = s p} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hsig, funext_iff]
    rw [e]
    refine MeasurableSet.iInter fun p => ?_
    have hA : Measurable fun t : ι → ℝ => ∑ k, p.1.1 k * t k + p.1.2 := by fun_prop
    generalize s p = sp
    cases sp with
    | zero =>
      simp only [SignType.zero_eq_zero, sign_eq_zero_iff]
      exact measurableSet_eq_fun hA measurable_const
    | neg =>
      simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
      exact measurableSet_lt hA measurable_const
    | pos =>
      simp only [SignType.pos_eq_one, sign_eq_one_iff]
      exact measurableSet_lt measurable_const hA
  have hgm : Measurable g := Finset.measurable_sum _ fun s _ =>
    Measurable.ite (hset s) measurable_const measurable_const
  exact hgm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem cfprt_measurableSet_cube hgf)

end Haar

/-! ### The additive characters of `ℤ/D` -/

section Char

theorem ts_eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  unfold eR
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e(x + k) = e(x)` for integers `k`. -/
theorem ts_eR_add_int (x : ℝ) (k : ℤ) : eR (x + k) = eR x := by
  rw [ts_eR_add]
  have : eR (k : ℝ) = 1 := by
    unfold eR
    have := Complex.exp_int_mul_two_pi_mul_I k
    rw [← this]
    congr 1
    push_cast
    ring
  rw [this, mul_one]

/-- `e(n/g) ≠ 1` unless `g ∣ n`. -/
theorem ts_eR_ne_one {g : ℕ} (hg : 0 < g) {n : ℤ} (hn : ¬ (g : ℤ) ∣ n) :
    eR ((n : ℝ) / g) ≠ 1 := by
  intro h
  unfold eR at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk' : (((n : ℝ) / g : ℝ) : ℂ) = (k : ℂ) := by
    have : (2 * Real.pi * Complex.I : ℂ) * (((n : ℝ) / g : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by rw [hk]; ring
    exact mul_left_cancel₀ hpi this
  have hk'' : (n : ℝ) / g = k := by exact_mod_cast hk'
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have : (n : ℝ) = g * k := by rw [← hk'']; field_simp
  exact hn ⟨k, by exact_mod_cast this⟩

/-- Paper: c:rank-resonance. The additive character `ζ ↦ e(κζ/g)` of `ℤ/D` (`g ∣ D`). -/
def resChar (κ : ℤ) (g D : ℕ) (ζ : ZMod D) : ℂ := eR ((κ : ℝ) * (ζ.val : ℝ) / g)

theorem resChar_norm (κ : ℤ) (g D : ℕ) (ζ : ZMod D) : ‖resChar κ g D ζ‖ = 1 :=
  cchar_norm_eR _

theorem resChar_intCast {g D : ℕ} (hD : 0 < D) (hg : g ∣ D) (κ n : ℤ) :
    resChar κ g D (n : ZMod D) = eR ((κ : ℝ) * n / g) := by
  have : NeZero D := ⟨hD.ne'⟩
  unfold resChar
  obtain ⟨e, he⟩ := hg
  have hval : ((n : ZMod D).val : ℤ) = n % D := ZMod.val_intCast n
  have hdiv : n = n % D + D * (n / D) := by
    have := Int.mul_ediv_add_emod n D
    linarith
  rcases Nat.eq_zero_or_pos g with hg0 | hg0
  · subst hg0
    simp
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  have e1 : (κ : ℝ) * n / g = (κ : ℝ) * ((n : ZMod D).val : ℝ) / g +
      ((κ * e * (n / D) : ℤ) : ℝ) := by
    have h1 : ((n : ZMod D).val : ℝ) = ((n % D : ℤ) : ℝ) := by exact_mod_cast hval
    rw [h1]
    have h2 : (n : ℝ) = ((n % D : ℤ) : ℝ) + (D : ℝ) * ((n / D : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    rw [h2, he]
    push_cast
    field_simp
  rw [e1, ts_eR_add_int]

/-- `e(κ(ζ − s)/g) = e(κζ/g) e(−κs/g)`. -/
theorem resChar_sub {g D : ℕ} (hD : 0 < D) (hg : g ∣ D) (κ : ℤ) (ζ : ZMod D) (s : ℤ) :
    resChar κ g D (ζ - (s : ZMod D)) = eR (((-(κ * s) : ℤ) : ℝ) / g) * resChar κ g D ζ := by
  have : NeZero D := ⟨hD.ne'⟩
  have hζ : ζ = (((ζ.val : ℤ) : ℤ) : ZMod D) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have e : ζ - (s : ZMod D) = (((ζ.val : ℤ) - s : ℤ) : ZMod D) := by
    rw [Int.cast_sub, ← hζ]
  rw [e, resChar_intCast hD hg]
  unfold resChar
  rw [← ts_eR_add]
  congr 1
  push_cast
  ring

end Char

/-! ### The shift of the common torus -/

section Shift

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem ts_trace_intCast_mul (n : ℤ) (x : Fld β) :
    Algebra.trace ℚ (Fld β) ((n : Fld β) * x) = n * Algebra.trace ℚ (Fld β) x := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem ts_trace_dualB_ofCoords (α : Fin (dimP β) → ℤ) (k : Fin (dimP β)) :
    Algebra.trace ℚ (Fld β) (dualB β k * ofCoords β α) = α k := by
  unfold ofCoords
  rw [Finset.mul_sum, map_sum]
  have e : ∀ j, Algebra.trace ℚ (Fld β) (dualB β k * ((α j : Fld β) * gen β ^ (j : ℕ))) =
      α j * (if j = k then 1 else 0) := by
    intro j
    rw [mul_left_comm, ts_trace_intCast_mul, trace_dualB_mul]
  rw [Finset.sum_congr rfl fun j _ => e j]
  simp

/-- Paper: c:rank-resonance (proof). If `Tr(cβ^R a) = 0` for `a = ∑_k α_kβ^k`, then
`α/D = Uy` for some real vector `y`, where `p_R(1/(cD)) = (a' + Uα')/M` is the representation of
Lemma `c:ray-tori`: the translation `x ↦ x + α/D` of the cover is a translation of the common
torus. -/
theorem ts_shift_solve (hβ0 : β ≠ 0) (c : Fld β) (hc : (c : ℝ) ≠ 0) {D M R : ℕ} (hD : 0 < D)
    (hM : 0 < M) (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (hrep : ∀ k, physPoint β (-((1 / (c : ℝ)) / ((D : ℝ) * β ^ R))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (M : ℕ))
    (α : Fin (dimP β) → ℤ) (hα : Algebra.trace ℚ (Fld β) (c * gen β ^ R * ofCoords β α) = 0) :
    ∃ y : Fin (dimP β - 1) → ℝ, ∀ k, ∑ p, (U k p : ℝ) * y p = (α k : ℝ) / D := by
  have hgen : gen β ≠ 0 := fun h => hβ0 (by rw [← coe_gen β, h]; rfl)
  have hc' : c ≠ 0 := fun h => hc (by rw [h]; rfl)
  have hD' : (D : Fld β) ≠ 0 := by exact_mod_cast hD.ne'
  have hM' : (M : Fld β) ≠ 0 := by exact_mod_cast hM.ne'
  set μ : Fld β := -(M : Fld β) / (c * D * gen β ^ R) with hμ
  have hμ0 : μ ≠ 0 := by
    rw [hμ]
    exact div_ne_zero (neg_ne_zero.2 hM') (mul_ne_zero (mul_ne_zero hc' hD') (pow_ne_zero _ hgen))
  -- the representation inside `ℚ(β)`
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
  have htrw : Algebra.trace ℚ (Fld β) w = 0 := by
    have e : w = (-(1 / (M : ℚ))) • (c * gen β ^ R * ofCoords β α) := by
      rw [Rat.smul_def, hw, hμ]
      push_cast
      field_simp
    rw [e, map_smul, hα, smul_zero]
  refine ⟨fun p => ((Algebra.trace ℚ (Fld β) (gen β ^ ((p : ℕ) + 1) * w) : ℚ) : ℝ), fun k => ?_⟩
  have key : ∑ p, (U k p : ℚ) * Algebra.trace ℚ (Fld β) (gen β ^ ((p : ℕ) + 1) * w) =
      (α k : ℚ) / D := by
    have h1 : Algebra.trace ℚ (Fld β) (μ * dualB β k * w) =
        ∑ p, (U k p : ℚ) * Algebra.trace ℚ (Fld β) (gen β ^ ((p : ℕ) + 1) * w) := by
      rw [hμk, add_mul, map_add, ts_trace_intCast_mul, htrw, mul_zero, zero_add, Finset.sum_mul,
        map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_assoc, ts_trace_intCast_mul]
    have h2 : μ * dualB β k * w = (1 / (D : ℚ)) • (dualB β k * ofCoords β α) := by
      rw [Rat.smul_def, hw]
      push_cast
      field_simp
    rw [← h1, h2, map_smul, ts_trace_dualB_ofCoords, smul_eq_mul]
    ring
  have := congrArg (fun q : ℚ => (q : ℝ)) key
  push_cast at this
  exact this

/-- The common-torus point moves by `Uy` when the parameter is translated along the coordinate
block `l₀` (with `A_{l₀} ≠ 0`). -/
def tsShiftParam {s : ℕ} (A : Fin s → ℤ) (l₀ : Fin s) (y : Fin (dimP β - 1) → ℝ) :
    Fin s × Fin (dimP β - 1) → ℝ :=
  fun lp => if lp.1 = l₀ then y lp.2 / (A l₀ : ℝ) else 0

theorem ts_torus_shift (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (M : ℕ) (vu vj : ℤ) {s : ℕ} (A : Fin s → ℤ) (l₀ : Fin s) (hA : A l₀ ≠ 0)
    (y : Fin (dimP β - 1) → ℝ) (t : Fin s × Fin (dimP β - 1) → ℝ) :
    cTermTorusPt a U M vu vj A (t + tsShiftParam A l₀ y) =
      cTermTorusPt a U M vu vj A t + fun k => ∑ p, (U k p : ℝ) * y p := by
  have hA' : (A l₀ : ℝ) ≠ 0 := by exact_mod_cast hA
  funext k
  have e : ∀ lp : Fin s × Fin (dimP β - 1),
      (U k lp.2 : ℝ) * (A lp.1 : ℝ) * tsShiftParam A l₀ y lp =
        if lp.1 = l₀ then (U k lp.2 : ℝ) * y lp.2 else 0 := by
    intro lp
    unfold tsShiftParam
    split_ifs with h
    · rw [h]; field_simp
    · ring
  have hS : ∑ lp : Fin s × Fin (dimP β - 1),
      (U k lp.2 : ℝ) * (A lp.1 : ℝ) * tsShiftParam A l₀ y lp = ∑ p, (U k p : ℝ) * y p := by
    rw [Finset.sum_congr rfl fun lp _ => e lp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  simp only [cTermTorusPt, Pi.add_apply, mul_add, Finset.sum_add_distrib, hS]
  ring

/-- Integer translations of the common-torus parameter are integer translations of the point. -/
theorem ts_torus_int (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (M : ℕ) (vu vj : ℤ) {s : ℕ} (A : Fin s → ℤ) (t : Fin s × Fin (dimP β - 1) → ℝ)
    (z : Fin s × Fin (dimP β - 1) → ℤ) :
    cTermTorusPt a U M vu vj A (t + fun i => (z i : ℝ)) =
      cTermTorusPt a U M vu vj A t + fun k => ((∑ lp, U k lp.2 * A lp.1 * z lp : ℤ) : ℝ) := by
  funext k
  simp only [cTermTorusPt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

/-- Paper: c:rank-resonance (proof). The element `a = γ₀^R(β^i − G_i)`,
`γ₀ = β^{d−1} + f_{d−1}β^{d−2} + ⋯ + f_1` (so `βγ₀ = −f₀`): `Tr(cβ^R a) = 0` when
`Tr(c) = 1` and `Tr(cβ^i) = G_i`, and `∑_k α_k ≡ ev(a) ≡ (−f₀)^R(1 − G_i) (mod D)` for its
coordinates `α`. -/
theorem ts_resonant_vec (hβ0 : β ≠ 0) (c : Fld β) (htr0 : Algebra.trace ℚ (Fld β) c = 1)
    (i : ℕ) (Gi : ℤ) (htri : Algebra.trace ℚ (Fld β) (c * gen β ^ i) = Gi) (R : ℕ) :
    ∃ α : Fin (dimP β) → ℤ, Algebra.trace ℚ (Fld β) (c * gen β ^ R * ofCoords β α) = 0 ∧
      ((∑ k, α k : ℤ) : ZMod (resonanceD β)) =
        (((-(minpoly ℤ β).coeff 0) ^ R * (1 - Gi) : ℤ) : ZMod (resonanceD β)) := by
  set f := minpoly ℤ β with hf
  set q : ℤ[X] := (divX f) ^ R * (X ^ i - C Gi) with hq
  have hmem : aeval β q ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, rfl⟩
  obtain ⟨α, hα⟩ := exists_int_coords hmem
  refine ⟨α, ?_, ?_⟩
  · -- inside `ℚ(β)`
    have hcoe : ∀ p : ℤ[X], ((aeval (gen β) p : Fld β) : ℝ) = aeval β p := by
      intro p
      exact (Polynomial.aeval_algebraMap_apply ℝ (gen β) p).symm
    have hof : ofCoords β α = aeval (gen β) q := by
      apply Subtype.ext
      rw [coe_ofCoords, hcoe, hα]
    have hf0 : aeval (gen β) f = 0 := by
      apply Subtype.ext
      rw [hcoe, hf, minpoly.aeval]
      rfl
    have hγ : gen β * aeval (gen β) (divX f) = -((f.coeff 0 : ℤ) : Fld β) := by
      have h := congrArg (aeval (gen β)) (divX_mul_X_add f)
      rw [map_add, map_mul, aeval_X, aeval_C, hf0] at h
      have : (algebraMap ℤ (Fld β)) (f.coeff 0) = ((f.coeff 0 : ℤ) : Fld β) := rfl
      rw [this] at h
      linear_combination h
    have e : c * gen β ^ R * ofCoords β α =
        ((-(f.coeff 0 : ℤ)) ^ R : ℤ) • (c * gen β ^ i) -
          (((-(f.coeff 0 : ℤ)) ^ R * Gi : ℤ) : ℚ) • c := by
      rw [hof, hq, map_mul, map_pow, map_sub, map_pow, aeval_X, aeval_C]
      have : (algebraMap ℤ (Fld β)) Gi = (Gi : Fld β) := rfl
      rw [this]
      have e2 : c * gen β ^ R * (aeval (gen β) (divX f) ^ R * (gen β ^ i - (Gi : Fld β))) =
          c * (gen β * aeval (gen β) (divX f)) ^ R * (gen β ^ i - (Gi : Fld β)) := by ring
      rw [e2, hγ, zsmul_eq_mul, Rat.smul_def]
      push_cast
      ring
    rw [e, map_sub, map_zsmul, map_smul, htri, htr0, zsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  · -- the evaluation
    have h1 : (∑ k, (α k : ℝ) * β ^ (k : ℕ)) = aeval β (resShiftPoly α 0) := by
      rw [res_shiftPoly_aeval, pow_zero, one_mul]
    have hmemq := calg_aeval_mem_zinv hβ0 q
    have hmems := calg_aeval_mem_zinv hβ0 (resShiftPoly α 0)
    have heq : (⟨aeval β q, hmemq⟩ : ZInv β) = ⟨aeval β (resShiftPoly α 0), hmems⟩ :=
      Subtype.ext (by simp only; rw [hα, h1])
    have hev := congrArg (calgEv β) heq
    rw [calgEv_aeval hβ0, calgEv_aeval hβ0, res_shiftPoly_eval_one] at hev
    rw [← hev, hq, eval_mul, eval_pow, eval_sub, eval_pow, eval_X, eval_C, one_pow]
    have h2 : (divX f).eval 1 = f.eval 1 - f.coeff 0 := by
      have h := congrArg (eval 1) (divX_mul_X_add f)
      rw [eval_add, eval_mul, eval_X, eval_C, mul_one] at h
      linarith
    have h3 : ((f.eval 1 : ℤ) : ZMod (resonanceD β)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd.2 dvd_rfl
    rw [h2]
    push_cast
    rw [h3, zero_sub]

end Shift

end GelfondSarnak.PisotResidues
