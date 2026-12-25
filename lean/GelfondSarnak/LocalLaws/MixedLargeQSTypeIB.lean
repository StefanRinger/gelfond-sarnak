import GelfondSarnak.LocalLaws.MixedLargeQSTypeIA

/-!
# Mixed character bounds, case Q, Type I: the representation of a long box

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Q, Type I: given the tests of case Q on the data measure of the retained points of a box
`[A₀, A₀ + L) ⊂ J` and the weighted translation, `mixedQ_box_rep` (grid readings up to `J_z`,
exact ordinary readings, smoothed lower Zeckendorf functions of radius `N^{-A_*}`, constant
high words) and `mixedQ_rep_add` (the points of `J` outside the box) give the representation of
`Y^{-1} ∑_{y ∈ J} f(m₁ y)` with the counted error.

* `mixedQPPI`, `mixedQwI`, `mixedQGI`: the data, the weight and the summand of Type I;
* `mixedQZI`: the step bound `Z = ⌊N²⌋ + B_p D_0 U T`;
* `mixedQ_typeI_rep`: the representation with the counted error.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The data of Type I: `P(m₁(y + z))`, `B₀ = B_p`, `D₀ = mixedQD0`. -/
def mixedQPPI {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) {q : ℕ} (hq : 2 ≤ q)
    (cs : MixedShapeConsts) (ε N : ℝ) (m₁ : ℕ) (hm₁ : 1 ≤ m₁) :
    MixedQSPoly (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) :=
  mixedQPP hP1 hq 1 (Or.inl rfl) cs ε N (fun _ => (m₁ : ℤ))
    (fun _ => by exact_mod_cast (show m₁ ≠ 0 by omega))

/-- The weight of Type I (all rows `α y^ρ`, `s' = s + 1`, `lset = {s}`). -/
def mixedQwI (s : ℕ) (N : ℝ) (D₀ : ℕ) : ℤ → ℤ → ℝ := fun y u =>
  mixedsW 1 (s + 1) {s} 1 N D₀ (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) (y : ℝ) u

theorem mixedQwI_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (D₀ : ℕ) (y u : ℤ) :
    0 ≤ mixedQwI s N D₀ y u := mixedsW_nonneg one_pos hN _ _ _ _ _

/-- The summand of Type I: `f(m₁ y)`. -/
def mixedQGI (P : Polynomial ℚ) (q : ℕ) (θ α : ℝ) (D : Polynomial ℝ) (m₁ : ℕ) : ℕ → ℂ :=
  fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α) D
    (m₁ * y)

theorem mixedQGI_norm (P : Polynomial ℚ) (q : ℕ) (θ α : ℝ) (D : Polynomial ℝ) (m₁ n : ℕ) :
    ‖mixedQGI P q θ α D m₁ n‖ ≤ 1 := by
  simp only [mixedQGI, mixedPhase]; rw [eR_eq_e, GelfondSarnak.norm_e]

/-- The step bound `Z = ⌊N²⌋ + B_p D_0 U T`. -/
def mixedQZI (P : Polynomial ℚ) (q : ℕ) (ε N : ℝ) (U : ℕ) : ℕ :=
  ⌊N ^ 2⌋₊ + csmp4Bp P * mixedQD0 q P.natDegree ε N * U * mixedQT q ε N

open Classical in
/-- Paper: `cllt:mixed-translation`, case Q, Type I: the representation of a box sum with
the counted error `C_t N^{-2} + 2(#grid-bad + #smooth-bad)/Y + N^K #high-change/Y +
#(J \ box)/Y`. -/
theorem mixedQ_typeI_rep {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {υ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 20) {CA Lstar : ℝ}
    (hCA : 0 ≤ CA) (hL : 0 < Lstar + 1) (hS : MixedQZSmoothStatement)
    {ε N Y X : ℝ} (hε : 0 < ε) (hsc : MixedQScaleOK q ε N) (hN4 : 4 ≤ N) (θ α : ℝ)
    (D : Polynomial ℝ) (hD : D.natDegree ≤ k) (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (hXY : X = m₁ * Y)
    (hY1 : 1 ≤ Y)
    (hne : Nonempty (MixedQLab 1 (mixedQnO q P.natDegree Lstar ε N)
      (mixedQnZ q P.natDegree Lstar ε N)))
    (hfr : MixedFrameOK (mixedQFrame 1 q P.natDegree Lstar ε N hne) N (mixedQRadix q ε N : ℝ) ε
      0 CA (1 / 2) (Lstar + 1))
    {x₀ CR : ℝ}
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hCR0 : 0 ≤ CR) (hcovR : CR * (2 * X) ^ P.natDegree < N ^ Lstar) (hL0 : 0 ≤ Lstar)
    (Jz : ℕ) (hidx : MixedQIdxOK q P.natDegree Lstar ε N Jz)
    (J : Finset ℕ) (hJu : ∀ n ∈ J, (n : ℝ) < 2 * Y) (Anat L : ℕ) (hAY : Y ≤ Anat)
    (hx₀ : x₀ ≤ Anat)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (bad : Finset ℤ) (U : ℕ) {Ctr : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (mixedQT q ε N)
            (csmp4Bp P * mixedQD0 q P.natDegree ε N)
            (mixedQwI P.natDegree N (mixedQD0 q P.natDegree ε N) ((Anat : ℤ) + n)) F
            ((Anat : ℤ) + n)‖ ≤ Ctr * N ^ (-2 : ℝ))
    (hHyp : MixedLocalHypQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) (mixedQFrame 1 q P.natDegree Lstar ε N hne) ε N
      (mixedQDataOf (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
        (csmp3Jg (Anat : ℤ) L bad) U Y (by linarith)
        (mixedQwI P.natDegree N (mixedQD0 q P.natDegree ε N))
        (mixedQwI_nonneg (by linarith [hsc.N_gt]) _))) :
    MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) ε N k α Y (mixedQGI P q θ α D m₁) J
      (Ctr * N ^ (-2 : ℝ) +
        2 * ((((Finset.range L).filter (fun n : ℕ =>
            mixedQGridBad (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
              Lstar ε N Jz ((Anat : ℤ) + n))).card : ℝ) +
          (((Finset.range L).filter (fun n : ℕ =>
            mixedQSmoothBad (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
              ε N (N ^ (-mixedAstar P.natDegree)) ((Anat : ℤ) + n))).card : ℝ)) / Y +
        N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (((Finset.range L).filter (fun n : ℕ =>
          mixedQTermChange (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
            (mixedQZh q ε N Jz) (mixedQZI P q ε N U) ((Anat : ℤ) + n))).card : ℝ) / Y +
        ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y) := by
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hA1 : (1 : ℝ) ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨hrd, -⟩ := mixedQ_readings (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
    hP m₁ hm₁ (fun _ => rfl) hRmono hCR (Anat : ℤ) (by push_cast; exact hx₀) hA1
  -- the readings are the values and lie below `Q^{J_top}`
  have hVN : ∀ n < L, ∀ i, ((mixedQVN (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁
      hm₁) i ((Anat : ℤ) + n) : ℕ) : ℝ) =
      mixedQVR (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) i
        (((Anat : ℤ) + n : ℤ) : ℝ) := fun n _ i => (hrd i _ (by omega)).1
  have hJtop : N ^ Lstar ≤ (mixedQRadix q ε N : ℝ) ^ mixedQJtop q Lstar ε N :=
    mixedQ_pow_exp_ge hε hL0 hsc
  have hcov : ∀ n < L, ∀ i, ((mixedQVN (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁
      hm₁) i ((Anat : ℤ) + n) : ℕ) : ℤ) <
      (mixedQRadix q ε N : ℤ) ^ mixedQJtop q Lstar ε N := by
    intro n hn i
    obtain ⟨h1, h2⟩ := hrd i ((Anat : ℤ) + n) (by omega)
    have hmem : ((Anat : ℤ) + n).toNat ∈ J :=
      hsub (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
    have hz2 : (((Anat : ℤ) + n : ℤ) : ℝ) < 2 * Y := by
      have := hJu _ hmem
      have e : ((((Anat : ℤ) + n).toNat : ℕ) : ℝ) = (((Anat : ℤ) + n : ℤ) : ℝ) := by
        have : ((Anat : ℤ) + n).toNat = Anat + n := by omega
        rw [this]; push_cast; ring
      rwa [e] at this
    have hz0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by push_cast; positivity
    have h3 : (m₁ : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) ≤ 2 * X := by rw [hXY]; nlinarith
    have h4 : CR * ((m₁ : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ)) ^ P.natDegree ≤
        CR * (2 * X) ^ P.natDegree :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) hCR0
    have h5 : ((mixedQVN (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) i
        ((Anat : ℤ) + n) : ℕ) : ℝ) < (mixedQRadix q ε N : ℝ) ^ mixedQJtop q Lstar ε N := by
      rw [h1]; exact lt_of_le_of_lt (h2.trans h4) (hcovR.trans_le hJtop)
    exact_mod_cast h5
  -- the smoothing radius
  have hA1' : (1 : ℝ) ≤ mixedAstar P.natDegree := by unfold mixedAstar; linarith
  have hN4' : (4 : ℝ) ≤ N ^ mixedAstar P.natDegree := by
    refine hN4.trans ?_
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ mixedAstar P.natDegree := Real.rpow_le_rpow_of_exponent_le hN1.le hA1'
  have hρ : 0 < N ^ (-mixedAstar P.natDegree) := Real.rpow_pos_of_pos hN0 _
  have hρ4 : N ^ (-mixedAstar P.natDegree) ≤ 1 / 4 := by
    rw [Real.rpow_neg hN0.le, one_div]; exact inv_anti₀ (by norm_num) hN4'
  have hρN : (N ^ (-mixedAstar P.natDegree))⁻¹ ≤ 2 * N ^ mixedAstar P.natDegree := by
    rw [Real.rpow_neg hN0.le, inv_inv]
    have : 0 ≤ N ^ mixedAstar P.natDegree := by positivity
    linarith
  -- the step bound
  have hZ : ∀ u : ℕ, u ≤ U → ∀ x : ℕ, x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, t ≤ mixedQT q ε N →
      x + (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁).B₀ *
        (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁).D₀ * u * t ≤
        mixedQZI P q ε N U := by
    intro u hu x hx t ht
    show x + csmp4Bp P * mixedQD0 q P.natDegree ε N * u * t ≤
      ⌊N ^ 2⌋₊ + csmp4Bp P * mixedQD0 q P.natDegree ε N * U * mixedQT q ε N
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (csmp4Bp P * mixedQD0 q P.natDegree ε N) hu) ht
    omega
  -- the summands
  have hGact : ∀ n < L, mixedQGI P q θ α D m₁ ((Anat : ℤ) + n).toNat =
      mixedQAct (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) θ α D
        ((Anat : ℤ) + n) := by
    intro n _
    have e1 : ((Anat : ℤ) + n).toNat = Anat + n := by omega
    rw [e1]
    have hA1n : 1 ≤ Anat := by exact_mod_cast hY1.trans hAY
    have hy : 1 ≤ m₁ * (Anat + n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine (mixedQ_act_typeI hP (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
      rfl rfl rfl θ α D m₁ (fun _ => rfl) (Anat + n) hy).trans ?_
    congr 1
  have hWmax : ∀ (y u : ℤ), mixedQwI P.natDegree N (mixedQD0 q P.natDegree ε N) y u ≤
      N ^ (mixedK 1 (P.natDegree + 1) : ℝ) := fun y u =>
    mixedsW_le (by norm_num) 1 (P.natDegree + 1) {P.natDegree} le_rfl hN1.le _ _ _ (y : ℝ) u
  have hrep := mixedQ_box_rep (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
    θ α D k hD hY0 Jz hidx hne hfr (Anat : ℤ) (by positivity) L bad U
    (mixedQwI P.natDegree N (mixedQD0 q P.natDegree ε N)) (mixedQwI_nonneg hN0 _) hWmax hHyp htr
    hS hρ hρ4 hρN hVN hcov (mixedQZI P q ε N U) hZ (mixedQGI P q θ α D m₁)
    (mixedQGI_norm P q θ α D m₁) hGact
  exact mixedQ_rep_add hrep hY0 (mixedQGI_norm P q θ α D m₁) hsub

end GelfondSarnak.LocalLaws
