import GelfondSarnak.LocalLaws.MixedLargeSRep
import GelfondSarnak.PisotNumeration.COstSGtAct
import GelfondSarnak.PisotNumeration.CSmp4Twist

/-!
# The grid summand of case Z

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z: "Write the digit
sum of each ordinary base as the sum over the lower windows `[0, H_a W_a)` and the upper
windows. … The exact readout at endpoint `Q_a^u` is `e(α_{aj} s_{q_a}(⌊Q_a {v/Q_a^u}⌋))`", and
Section `cllt:mixed-tests`: "At each ordinary base `q_a` all lower windows are independent of
`t`".

The grid summand `G̃ = G̃_z · Ω` is the grid summand of `COst` (`PisotNumeration.COst.costsGt`) for the
Zeckendorf frequencies `θ'_p = θ_p 1_{p ∈ S_z}` at all positions, times the ordinary factor `Ω`:
for every copy the lower windows `e(± ∑_a α'_{a,p} s_{q_a}(v mod Q_a^{H_a}))` (`mixedsOLower`)
and the exact readouts `e(± α'_{a,p} s_{q_a}(block))` of the upper windows (`mixedsOUpF`),
`α'_{a,p} = α_{a,p} 1_{p ∈ S_a}`.

* `mixeds_OLower_const`: the ordinary lower factors are constant along `z + B_p D₀ u t`;
* `mixedsGt_norm`, `mixeds_upperOK`: bounds and grid functions;
* `mixeds_Gt_factor`: on a translate with unchanged high words, `G̃` is the terminal constant
  times the integrand of the original mean over the frame;
* `mixeds_lower_eq`: the lower factor is `mixedZLower`;
* `mixeds_ord_omega`: the ordinary digit characters of one copy are the factor `Ω`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

theorem mixeds_mul_le_one {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    x * y ≤ 1 := by nlinarith

/-! ## Frequencies at all positions -/

/-- `θ'_p = θ_p` for `p ∈ S_z`, `0` otherwise. -/
def mixedsThZ (Sz : Finset ℕ) (θ : ℕ → ℝ) : ℕ → ℝ := fun p => if p ∈ Sz then θ p else 0

/-- `α'_{a,p} = α_{a,p}` for `p ∈ S_a`, `0` otherwise. -/
def mixedsAlO {r : ℕ} (S : Fin r → Finset ℕ) (α : Fin r → ℕ → ℝ) (a : Fin r) : ℕ → ℝ :=
  fun p => if p ∈ S a then α a p else 0

section omega

variable {sh : COstLShape} (pp : COstSPoly sh) {r : ℕ} (q : Fin r → ℕ) (S : Fin r → Finset ℕ)
  (α : Fin r → ℕ → ℝ) (ε N : ℝ)

/-- The ordinary lower factor of the copy `(i, j)`. -/
def mixedsOLower (i : Fin sh.ng) (j : Fin sh.nS) (v : ℝ) : ℂ :=
  GelfondSarnak.e (ccharSign i * ∑ a, mixedsAlO S α a (pp.jj j) *
    (mixedsOLow (q a) (mixedsOQ (q a) ε N) (mixedsOH (q a) ε N) v : ℝ))

/-- The upper factor of the ordinary label `b` at the copy `j`: the readout character. -/
def mixedsOUpF (b : mixedsOrdL sh.ng r q sh.Lstar ε N) (j : Fin sh.nS) (p : Fin 2 → ℝ) : ℂ :=
  GelfondSarnak.e (ccharSign b.1 * mixedsAlO S α b.2.1 (pp.jj j) *
    (mixedsORead (q b.2.1) (mixedsOQ (q b.2.1) ε N) p : ℝ))

/-- The ordinary upper coordinate of a label. -/
def mixedsOV' (b : mixedsOrdL sh.ng r q sh.Lstar ε N) : Fin 2 → ℝ :=
  mixedsOV (mixedsOQ (q b.2.1) ε N) (mixedsOU b)

/-- The ordinary factor `Ω(z)`. -/
def mixedsOmega (z : ℤ) : ℂ :=
  (∏ i, ∏ j, mixedsOLower pp q S α ε N i j (costsVR pp i j z)) *
    ∏ b : mixedsOrdL sh.ng r q sh.Lstar ε N, ∏ j,
      mixedsOUpF pp q S α ε N b j (fun m => costsVR pp b.1 j z * mixedsOV' q ε N b m)

theorem mixedsOLower_norm (i : Fin sh.ng) (j : Fin sh.nS) (v : ℝ) :
    ‖mixedsOLower pp q S α ε N i j v‖ ≤ 1 := by
  unfold mixedsOLower; rw [GelfondSarnak.norm_e]

theorem mixedsOUpF_norm (b : mixedsOrdL sh.ng r q sh.Lstar ε N) (j : Fin sh.nS)
    (p : Fin 2 → ℝ) : ‖mixedsOUpF pp q S α ε N b j p‖ ≤ 1 := by
  unfold mixedsOUpF; rw [GelfondSarnak.norm_e]

theorem mixedsOUpF_grid (b : mixedsOrdL sh.ng r q sh.Lstar ε N) (j : Fin sh.nS) :
    CUpGridFunction 2 (mixedsOQ (q b.2.1) ε N) (mixedsOUpF pp q S α ε N b j) :=
  mixedsORead_grid (q b.2.1) (mixedsOQ (q b.2.1) ε N) (ccharSign b.1 * mixedsAlO S α b.2.1 (pp.jj j))

theorem mixedsOmega_norm (z : ℤ) : ‖mixedsOmega pp q S α ε N z‖ ≤ 1 := by
  unfold mixedsOmega
  rw [norm_mul]
  have h1 := costs_prod_norm_le _ fun i => costs_prod_norm_le _ fun j =>
    mixedsOLower_norm pp q S α ε N i j (costsVR pp i j z)
  have h2 := costs_prod_norm_le (ι := mixedsOrdL sh.ng r q sh.Lstar ε N) _ fun b =>
    costs_prod_norm_le _ fun j => mixedsOUpF_norm pp q S α ε N b j
      (fun m => costsVR pp b.1 j z * mixedsOV' q ε N b m)
  exact mixeds_mul_le_one h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- Paper: `cllt:mixed-tests`, "all lower windows are independent of `t`, since `Q_a^{H_a}`
divides `D_0`". -/
theorem mixeds_OLower_const (y : ℤ) (u : ℕ) (T : ℕ) :
    MixedLowerConst N T (pp.Bp * (mixedsD0 q ε N * u))
      (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
      (mixedsOLower pp q S α ε N) := by
  intro i j z t _ _
  unfold mixedsOLower
  suffices h : ∀ a, mixedsOLow (q a) (mixedsOQ (q a) ε N) (mixedsOH (q a) ε N)
      ((csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y).eval
        ((z : ℝ) + ((pp.Bp * (mixedsD0 q ε N * u) : ℕ) : ℝ) * (t : ℝ))) =
      mixedsOLow (q a) (mixedsOQ (q a) ε N) (mixedsOH (q a) ε N)
      ((csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y).eval (z : ℝ)) by
    simp only [h]
  intro a
  obtain ⟨K, hK⟩ := mixeds_datum_shift sh.s pp.cf pp.Bp_pos (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j))
    y (mixedsD0 q ε N) u z t
  rw [hK, mixedsOLow_shift]
  have hd := mixeds_dvd_D0 q ε N a
  obtain ⟨c, hc⟩ := hd
  refine ⟨c * K, ?_⟩
  rw [hc]
  push_cast
  ring

end omega

/-! ## The grid summand -/

section gt

variable {sh : COstLShape} (pp : COstSPoly sh) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
  (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (ε N : ℝ) (D : Polynomial ℝ)
  {R : ℕ} (hR : 0 < R) (Jt : ℕ)

/-- The grid summand `G̃ = G̃_z · Ω` of case Z. -/
def mixedsGt (z : ℤ) : ℂ :=
  costsGt mixedZeckA pp ε N (mixedsThZ Sz θ) D hR Jt z * mixedsOmega pp q S α ε N z

theorem mixedsGt_norm (hmono : Monotone (costlh mixedZeckA ε N)) (hH : 1 ≤ costlH ε) (z : ℤ) :
    ‖mixedsGt pp q Sz S θ α ε N D hR Jt z‖ ≤ 1 := by
  unfold mixedsGt
  rw [norm_mul]
  exact mixeds_mul_le_one (costsGt_norm mixedZeckA pp ε N _ D hR Jt hmono hH z)
    (mixedsOmega_norm pp q S α ε N z) (norm_nonneg _) (norm_nonneg _)

/-- The upper factors of the frame: the `COst` grid functions at the Zeckendorf labels and the
readout characters at the ordinary labels. -/
def mixedsUpF (b : (Fin sh.ng × Fin (costlUpperCount sh ε)) ⊕ mixedsOrdL sh.ng r q sh.Lstar ε N)
    (j : Fin sh.nS) : (Fin 2 → ℝ) → ℂ :=
  Sum.elim (fun b j => costsFup mixedZeckA ε N hR Jt (ccharSign b.1 * mixedsThZ Sz θ (pp.jj j)) b.2)
    (fun b j => mixedsOUpF pp q S α ε N b j) b j

/-- The lower factor `G̃_z`-part times `Ω`-part. -/
def mixedsLow (i : Fin sh.ng) (j : Fin sh.nS) (v : ℝ) : ℂ :=
  costlLowerValue mixedZeckA sh.g₀ ε N i (costsLower (ccharSign i * mixedsThZ Sz θ (pp.jj j))) v *
    mixedsOLower pp q S α ε N i j v

/-- Paper: `cllt:jointtrans`: on a translate `y + w`, `w = x + d t`, with the high words of
`y`, the grid summand is the terminal constant times the integrand of the original mean of the
datum at `y` over the frame. -/
theorem mixeds_Gt_factor (y : ℤ) (dst : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (x t : ℤ)
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * D.eval ((pp.mm i : ℝ) * (((y + x + dst * t : ℤ)) : ℝ)))
    (hterm : ∀ i j, costsHigh mixedZeckA (costlh mixedZeckA ε N Jt)
        (costsVN pp i j (y + x + dst * t)) =
      costsHigh mixedZeckA (costlh mixedZeckA ε N Jt) (costsVN pp i j y))
    (hne : 0 < costlUpperCount sh ε) :
    mixedsGt pp q Sz S θ α ε N D hR Jt (y + x + dst * t) =
      costsTermC mixedZeckA pp ε N (mixedsThZ Sz θ) Jt y *
        csmp4Integrand dst tw
          (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          (mixedsFrame sh r q sh.Lstar ε N hne).grp (mixedsFrame sh r q sh.Lstar ε N hne).v
          (mixedsUpF pp q Sz S θ α ε N hR Jt) (mixedsLow pp q Sz S θ α ε N) x t := by
  have hV : ∀ i j, costsVR pp i j (((y + x + dst * t : ℤ)) : ℝ) =
      (csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y).eval
        ((x : ℝ) + dst * t) := by
    intro i j
    rw [csmp2PolyX_eval]
    unfold costsVR
    push_cast
    ring_nf
  have h1 := costs_Gt_factor mixedZeckA pp ε N (mixedsThZ Sz θ) D hR Jt y dst tw x t htw hterm
  have h2 := mixeds_integrand_sum dst tw
    (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
    (Prod.fst : Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.ng)
    (Prod.fst : mixedsOrdL sh.ng r q sh.Lstar ε N → Fin sh.ng)
    (costlUpperV mixedZeckA sh ε N) (mixedsOV' q ε N)
    (fun b j => costsFup mixedZeckA ε N hR Jt (ccharSign b.1 * mixedsThZ Sz θ (pp.jj j)) b.2)
    (fun b j => mixedsOUpF pp q S α ε N b j)
    (fun i j => costlLowerValue mixedZeckA sh.g₀ ε N i
      (costsLower (ccharSign i * mixedsThZ Sz θ (pp.jj j))))
    (mixedsOLower pp q S α ε N) x t
  have hS : (mixedsUpF pp q Sz S θ α ε N hR Jt) =
      Sum.elim (fun b j => costsFup mixedZeckA ε N hR Jt
        (ccharSign b.1 * mixedsThZ Sz θ (pp.jj j)) b.2)
        (fun b j => mixedsOUpF pp q S α ε N b j) := by
    funext b j
    cases b <;> rfl
  show _ = _ * csmp4Integrand dst tw _ (Sum.elim Prod.fst Prod.fst)
    (Sum.elim (costlUpperV mixedZeckA sh ε N) (mixedsOV' q ε N)) _ _ x t
  rw [hS]
  unfold mixedsLow
  rw [h2]
  unfold mixedsGt
  rw [h1, mul_assoc]
  congr 2
  unfold mixedsOmega
  simp only [hV]

/-- Paper: `cllt:jointtree`, "with factor `1` at absent positions": the lower factor of the
grid summand has the form of `mixedZLower` with the `COst` lower factors `costsLower(± θ'_p)`,
when the Zeckendorf copies `zc` are those with position in `S_z`. -/
theorem mixeds_lower_eq (zc : Finset (Fin sh.nS)) (hzc : ∀ j, j ∈ zc ↔ pp.jj j ∈ Sz)
    (hmono : Monotone (costlh mixedZeckA ε N)) (hH : 1 ≤ costlH ε) (i : Fin sh.ng)
    (j : Fin sh.nS) (v : ℝ) :
    mixedsLow pp q Sz S θ α ε N i j v =
      (if j ∈ zc then costlLowerValue mixedZeckA sh.g₀ ε N i
        (costsLower (ccharSign i * mixedsThZ Sz θ (pp.jj j))) v else 1) *
        mixedsOLower pp q S α ε N i j v := by
  unfold mixedsLow
  by_cases hj : j ∈ zc
  · rw [if_pos hj]
  · rw [if_neg hj]
    have hp : pp.jj j ∉ Sz := fun h => hj ((hzc j).mpr h)
    have h0 : mixedsThZ Sz θ (pp.jj j) = 0 := by unfold mixedsThZ; rw [if_neg hp]
    rw [h0, mul_zero, costs_lower_value hmono hH, zero_mul, eR_eq_e, GelfondSarnak.e_zero]

end gt

end GelfondSarnak.LocalLaws
