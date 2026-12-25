import GelfondSarnak.AutomaticOrbits.DilationF1Tests

/-!
# The local model of `F1` at one scale

Paper, `appendices/integer-fixed.tex` ("Data: average `n` over the interval and
`u_0 ∈ {1,…,R_0}` independently, with data mass `1/(XR_0)` per pair. Take `d_0=BD'u_0` […]
The models are `P_{i,a}(z)=P(m_i(n+z))+b_a` […]") and the translation of
§`b:comparison-reduction` with `m_i ∈ {p,p'}` fixed and normalization `Y = X`.

* `dilF1Mult`: the multiplier of a group (`p` in the last group, `p'` in the first).
* `dilF1_model_at`: at one scale `N ≥ X^τ`, for a grid with the factorization
  `M_0 = D' R_0`, `M_0 ∣ D'^2`, and given the root tests (i) for every datum with leading
  coefficients `A m_g^s` and return modulus `R_0`, and the lower-slope tests (iii) for every data
  measure with the slopes `D'(u_0+1) m_g F'(m_g(n+x))`, the data `(n, u_0)` give a local model of
  the `F1` inputs: test (ii) holds with zero residual (`dilF1_expansion`), test (iv) is empty,
  the model equations hold at the integer points `n + x + B D'(u_0+1) t`, and the translation
  costs `2(Z + B M_0 T)/X`.

Deviation in presentation (not in content): the paper averages `u_0 ∈ {1, …, R_0}`; here
`u_0 + 1` with `u_0 < R_0`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter Polynomial
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- Paper, `F1`: the multiplier of a group, `m_2 = p` in the last group, `m_1 = p'`
otherwise. -/
def dilF1Mult {shape : LocalShape} (p p' : ℕ) (g : Fin shape.groups) : ℕ :=
  if g.val = 1 then p else p'

set_option maxHeartbeats 800000 in
/-- Paper: `integer-fixed.tex`, the local model of `F1` at one scale. The data are the
pairs `(n, u_0)` with mass `1/(XR_0)`, the models `P(m_g(n+z)) + b_a` with step `B D'(u_0+1)` and
return modulus `R_0`, twist `θ(n+z)`; tests (i) and (iii) are hypotheses (for every datum, every
data measure of this form), test (ii) holds with zero residual, test (iv) is empty. -/
theorem dilF1_model_at {t : ℕ} {q : Fin t → ℕ} {sel : Fin t} {template : CmpTemplate}
    (labels : DilSepShape template q sel)
    {P : Polynomial ℚ} (hs1 : 1 ≤ P.natDegree) (hdegs : template.shape.degree = P.natDegree)
    (htwist : 1 ≤ template.shape.twistDegree) (hmassB : 1 ≤ template.fixed.massBound)
    {Bd : ℕ} (hBd : 0 < Bd) {F : Polynomial ℤ}
    (hF : F.map (Int.castRingHom ℚ) = C (Bd : ℚ) * P)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p')
    {X N τ : ℝ} (hX : 0 < X) (hN2 : 2 ≤ N) (hNX : X ^ τ ≤ N)
    (grid : LocalGrid template.fixed (localEpsilon template.fixed) N) (r : ℕ)
    (hRsize : ((ℓ ^ r : ℕ) : ℝ) ≤ N ^ (19 / 25 : ℝ))
    (hMDR : grid.commonModulus = grid.commonModulus / ℓ ^ r * ℓ ^ r)
    (hMD2 : grid.commonModulus ∣ (grid.commonModulus / ℓ ^ r) ^ 2)
    (hD1 : 1 ≤ grid.commonModulus / ℓ ^ r)
    (hroot : ∀ datum : LocalDatum template.shape,
      (∀ g, datum.leading g = (P.leadingCoeff : ℝ) * (dilF1Mult p p' g : ℝ) ^ P.natDegree) →
      datum.returnModulus = ℓ ^ r → LocalRootTests grid datum)
    (hslopeTests : ∀ (K : ℕ), (K : ℝ) ≤ X →
      ∀ (data : LocalData template.shape (K * ℓ ^ r)),
      (∀ index, data.mass index = (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹) →
      ∀ (n₀ : ℤ) (slopes : LocalSlopes template.shape (K * ℓ ^ r) N),
      (∀ (i : Fin K) (u : Fin (ℓ ^ r)) x label,
        slopes (finProdFinEquiv (i, u)) x label =
          ((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
            ((((dilF1Mult p p' label.1 : ℕ) : ℤ) * (derivative F).eval
              (((dilF1Mult p p' label.1 : ℕ) : ℤ) * (n₀ + (i.val : ℤ) + (x.val : ℤ))) : ℤ) : ℝ)) →
      LocalSlopeTests grid data slopes)
    {errC errP : ℝ}
    (hcost : 2 * ((localOuterLength N + Bd * grid.commonModulus *
        localInnerLength template.fixed (localEpsilon template.fixed) N : ℕ) : ℝ) / X ≤
      errC * X ^ (-errP))
    (b : Fin t → ℤ) (θ : ℝ) (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X) :
    ∃ model : CmpModel template X τ (dilSepInput labels P b p p') (fun w => θ * w)
        (fun G => (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, G n) (errC * X ^ (-errP)),
      model.configuration.scale = N := by
  have hRpos : 0 < ℓ ^ r := pow_pos hℓ.out.pos r
  let mult : Fin template.shape.groups → ℕ := dilF1Mult p p'
  have hmult0 : ∀ g, 0 < mult g := by
    intro g
    simp only [mult, dilF1Mult]
    split_ifs <;> assumption
  -- the data: pairs `(n, u_0)`, `n ∈ [m₁, m₂]`, `u_0 < R_0`
  let K : ℕ := m₂ + 1 - m₁
  have hKX : (K : ℝ) ≤ X := by
    have : K ≤ m₂ := by omega
    exact (Nat.cast_le.mpr this).trans hm₂
  let Dp : ℕ := grid.commonModulus / ℓ ^ r
  have hstep : ∀ u : Fin (ℓ ^ r), 1 ≤ Bd * Dp * (u.val + 1) :=
    fun u => Nat.mul_pos (Nat.mul_pos hBd (by omega)) (Nat.succ_pos _)
  let datumOf : Fin K → Fin (ℓ ^ r) → LocalDatum template.shape := fun i u =>
    dilF1Datum template.shape P hdegs hs1 mult hmult0 (fun a => b (labels.mach a))
      ((m₁ + i.val : ℕ) : ℝ) (Bd * Dp * (u.val + 1)) (hstep u) (ℓ ^ r) hRpos θ htwist
  let data : LocalData template.shape (K * ℓ ^ r) :=
    { mass := fun _ => (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹
      mass_nonneg := fun _ => by positivity
      datum := fun index =>
        datumOf (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2 }
  have hmassSum : (∑ index : Fin (K * ℓ ^ r), data.mass index) ≤ template.fixed.massBound := by
    change (∑ _index : Fin (K * ℓ ^ r), (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹) ≤ template.fixed.massBound
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hRR : (0 : ℝ) < ((ℓ ^ r : ℕ) : ℝ) := by exact_mod_cast hRpos
    have : ((K * ℓ ^ r : ℕ) : ℝ) * (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹ = (K : ℝ) / X := by
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
      push_cast; field_simp
    rw [this]
    have : (K : ℝ) / X ≤ 1 := by rw [div_le_iff₀ hX]; linarith
    linarith
  -- the slopes `D'(u_0 + 1) m_g F'(m_g(n + x))`
  let V : Fin K → Fin (localOuterLength N) → Fin template.shape.groups → ℤ := fun i x g =>
    ((mult g : ℕ) : ℤ) * (derivative F).eval (((mult g : ℕ) : ℤ) *
      ((m₁ : ℤ) + (i.val : ℤ) + (x.val : ℤ)))
  let slopes : LocalSlopes template.shape (K * ℓ ^ r) N := fun index x label =>
    (Dp : ℝ) * (((finProdFinEquiv.symm index).2.val + 1 : ℕ) : ℝ) *
      (V (finProdFinEquiv.symm index).1 x label.1 : ℝ)
  have hslopes : ∀ (i : Fin K) (u : Fin (ℓ ^ r)) x label,
      slopes (finProdFinEquiv (i, u)) x label =
        ((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
          ((((dilF1Mult p p' label.1 : ℕ) : ℤ) * (derivative F).eval
            (((dilF1Mult p p' label.1 : ℕ) : ℤ) * ((m₁ : ℤ) + (i.val : ℤ) + (x.val : ℤ))) : ℤ) :
              ℝ) := by
    intro i u x label
    simp only [slopes, Equiv.symm_apply_apply, Dp, V, mult]
  have hev : ∀ (index : Fin (K * ℓ ^ r)) label (w : ℝ),
      ((data.datum index).polynomial label).eval w =
        (dilShiftPoly P (mult label.1) (b (labels.mach label.2.1))).eval
          (w + ((m₁ + (finProdFinEquiv.symm index).1.val : ℕ) : ℝ)) := by
    intro index label w
    exact dilF1ModelPoly_eval _ _ _ _ _
  have hstepEq : ∀ index : Fin (K * ℓ ^ r), ((data.datum index).step : ℝ) =
      ((Bd * Dp * ((finProdFinEquiv.symm index).2.val + 1) : ℕ) : ℝ) := fun _ => rfl
  -- test (ii) with zero residual
  have haffine : LocalAffineForm grid data slopes := by
    intro index _ x
    refine ⟨fun label hlabel => ?_, ?_⟩
    · rw [labels.retained_eq, Finset.mem_singleton] at hlabel
      rw [hlabel]
    intro z _ hzx label
    refine ⟨0, by rw [natDegree_zero]; exact Nat.zero_le _, fun t' _ => ?_, fun u _ => ?_⟩
    · have hzx' : ((ℓ ^ r : ℕ) : ℤ) ∣ z - (x.val : ℤ) := Int.ModEq.dvd hzx.symm
      have hMD : (grid.commonModulus : ℤ) ∣ (Dp : ℤ) ^ 2 := by exact_mod_cast hMD2
      have hDR : (Dp : ℤ) * ((ℓ ^ r : ℕ) : ℤ) = grid.commonModulus := by
        exact_mod_cast hMDR.symm
      obtain ⟨m, hm⟩ := dilF1_expansion hBd hF (mult label.1) (b (labels.mach label.2.1))
        ((m₁ : ℤ) + ((finProdFinEquiv.symm index).1.val : ℤ)) z (x.val : ℤ) t' (Dp : ℤ)
        ((ℓ ^ r : ℕ) : ℤ) (grid.commonModulus : ℤ)
        (((finProdFinEquiv.symm index).2.val + 1 : ℕ) : ℤ) hzx' hMD hDR
      refine ⟨m, ?_⟩
      rw [hev, hev, hstepEq, eval_zero, add_zero]
      have e1 : (z : ℝ) + ((Bd * Dp * ((finProdFinEquiv.symm index).2.val + 1) : ℕ) : ℝ) *
          (t' : ℝ) + ((m₁ + (finProdFinEquiv.symm index).1.val : ℕ) : ℝ) =
          (((m₁ : ℤ) + ((finProdFinEquiv.symm index).1.val : ℤ) + z +
            ((Bd : ℤ) * (Dp : ℤ) * (((finProdFinEquiv.symm index).2.val + 1 : ℕ) : ℤ)) * t' :
              ℤ) : ℝ) := by
        push_cast; ring
      have e2 : (z : ℝ) + ((m₁ + (finProdFinEquiv.symm index).1.val : ℕ) : ℝ) =
          (((m₁ : ℤ) + ((finProdFinEquiv.symm index).1.val : ℤ) + z : ℤ) : ℝ) := by
        push_cast; ring
      rw [e1, e2, hm]
      simp only [slopes, V]
      push_cast
      ring
    · rw [eval_zero, abs_zero]
      positivity
  have htests : LocalHypotheses grid data := by
    refine ⟨hmassSum, fun index _ => ⟨?_, ?_⟩, ⟨slopes, haffine, ?_⟩,
      singleton_retained_offset_tests grid labels.retained_eq data⟩
    · change ((ℓ ^ r : ℕ) : ℝ) ≤ Real.rpow N (19 / 25 : ℝ)
      exact hRsize
    · exact hroot (data.datum index) (fun g => rfl) rfl
    · exact hslopeTests K hKX data (fun _ => rfl) (m₁ : ℤ) slopes hslopes
  -- the configuration
  let configuration : CmpConfiguration template X τ :=
    { scale := N
      scale_ge_two := hN2
      scale_lower := hNX
      grid := grid
      count := K * ℓ ^ r
      data := data
      tests := htests }
  let Z := localOuterLength N
  let T := localInnerLength template.fixed (localEpsilon template.fixed) N
  let point : Fin (K * ℓ ^ r) → Fin Z → Fin T → ℤ := fun index x t =>
    (m₁ : ℤ) + ((finProdFinEquiv.symm index).1.val : ℤ) +
      ((x.val + Bd * Dp * ((finProdFinEquiv.symm index).2.val + 1) * t.val : ℕ) : ℤ)
  refine ⟨{ configuration := configuration
            point := point
            model_eq := ?_
            twist_eq := ?_
            translation := ?_ }, rfl⟩
  · intro index x t label
    change ((data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((data.datum index).step : ℝ) * (t.val : ℝ)) =
      (dilShiftPoly P (dilSepMultiplier p p' label) (b (labels.mach label.2.1))).eval
        ((point index x t : ℤ) : ℝ)
    rw [hev, hstepEq]
    have hml : mult label.1 = dilSepMultiplier p p' label := rfl
    rw [hml]
    congr 1
    simp only [point]
    push_cast
    ring
  · intro index x t
    change (C (θ * ((m₁ + (finProdFinEquiv.symm index).1.val : ℕ) : ℝ)) + C θ * Polynomial.X).eval
        ((x.val : ℝ) + ((data.datum index).step : ℝ) * (t.val : ℝ)) =
      θ * ((point index x t : ℤ) : ℝ)
    rw [hstepEq]
    simp only [eval_add, eval_C, eval_mul, eval_X, point]
    push_cast
    ring
  · intro G hG
    have hZ0 : 0 < Z := by
      have h := dil_outer_length_ge hN2
      have h4 : (2 : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by norm_num) hN2 2
      have h' : (0 : ℝ) < (localOuterLength N : ℝ) := by linarith
      exact_mod_cast h'
    have hT0 : 0 < T := by
      have hQpos : 0 < localRadix template.fixed (localEpsilon template.fixed) N :=
        pow_pos (by have := template.shape.base_ge_two template.fixed.reference.2.1; omega) _
      exact Nat.pos_of_ne_zero (pow_ne_zero _ hQpos.ne')
    have key := dil_translation_avg2_le hRpos hZ0 hT0 hX G hG (m₁ : ℤ) K
      (fun u x t => x.val + Bd * Dp * (u.val + 1) * t.val)
      (Z + Bd * grid.commonModulus * T) (fun u x t => by
        have hDu : Bd * Dp * (u.val + 1) ≤ Bd * grid.commonModulus :=
          calc Bd * Dp * (u.val + 1) ≤ Bd * Dp * ℓ ^ r := Nat.mul_le_mul_left _ u.isLt
            _ = Bd * grid.commonModulus := by rw [mul_assoc, ← hMDR]
        exact Nat.add_le_add x.isLt.le (Nat.mul_le_mul hDu t.isLt.le))
    have hsrc : (∑ n ∈ Finset.Icc m₁ m₂, G (n : ℤ)) =
        ∑ i ∈ Finset.range K, G ((m₁ : ℤ) + (i : ℤ)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      push_cast
      rfl
    have hfin : (∑ index : Fin (K * ℓ ^ r), (data.mass index : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (point index x t)) / ((Z : ℂ) * (T : ℂ)))) =
        ∑ i ∈ Finset.range K, ∑ u : Fin (ℓ ^ r), (((X * ((ℓ ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((∑ x : Fin Z, ∑ t : Fin T,
            G ((m₁ : ℤ) + (i : ℤ) + ((x.val + Bd * Dp * (u.val + 1) * t.val : ℕ) : ℤ))) /
            ((Z : ℂ) * (T : ℂ))) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [point, Equiv.symm_apply_apply]
      exact Fin.sum_univ_eq_sum_range (fun i => ∑ u : Fin (ℓ ^ r),
        (((X * ((ℓ ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((∑ x : Fin Z, ∑ t : Fin T,
            G ((m₁ : ℤ) + (i : ℤ) + ((x.val + Bd * Dp * (u.val + 1) * t.val : ℕ) : ℤ))) /
            ((Z : ℂ) * (T : ℂ)))) K
    change ‖(X : ℂ)⁻¹ * (∑ n ∈ Finset.Icc m₁ m₂, G (n : ℤ)) -
      ∑ index : Fin (K * ℓ ^ r), (data.mass index : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (point index x t)) / ((Z : ℂ) * (T : ℂ)))‖ ≤
      errC * X ^ (-errP)
    rw [hsrc, hfin]
    exact key.trans hcost

end GelfondSarnak.AutomaticOrbits
