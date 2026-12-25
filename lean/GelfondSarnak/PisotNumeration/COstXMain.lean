import GelfondSarnak.PisotNumeration.COstXStatement

/-!
# Theorem `c:ostrowski-character` (Uniform Ostrowski characters)

Paper, Appendix `pisot.tex`, proof of Theorem `c:ostrowski-character`: "Use the original word
replacement from Proposition c:ostrowski-sampling, then its positive translation. [...]
Theorem c:ostrowski-local, with `j_*` selected before averaging, gives the Type I bound
`Y N^{-ρΘ}` and the averaged maximal Type II bound `M² Y N^{-ρΘ}` [...]. With `U_ar = X^b` and
`E = X^{-bζ_2ρΘ/8}` the two hypotheses of Lemma a:l2-bilinear hold with `E, E²` in either
orientation. Proposition a:weight-transfer, linear Fourier expansion of the progression, and
dyadic summation give the assertion."

* `costx_box_bounds`: the uniform Type I and averaged Type II box bounds (`CNegBoxBounds` for
  the score `z_α` and `D = d_α`), from c:ostrowski-sampling (`costs_sampling`) and
  c:ostrowski-local (`costm_local`, through `costx_box_of_local`). The fixed exponent `ε` is
  chosen below the thresholds of the local theorem for all shapes (both group counts and every
  distinguished copy `j_*`) and of the sampling; the local constants are then made uniform
  over the finitely many shapes.
* `ostrowskiCharacter_holds : COstCharacterStatement`: the theorem, by the generic transfer
  `cneg_bound_of_box` (a:l2-bilinear, a:weight-transfer, the linear Fourier expansion of the
  progression and the dyadic summation; the copy of the case-(P) assembly for an
  arbitrary integer score).

The proof uses neither weak finiteness (Ostrowski expansions are finite) nor GRH nor the
Subspace Theorem.

## Deviations from the paper

* The distinguished copy `j_*` is fixed instead of the maximum; the bound is asserted for every
  `j₀ ∈ S` separately (equivalent to the paper's `Θ = max_j ‖d_α θ_j‖²`).
* The saving exponent is not the paper's explicit `ρ = min(1, 5υ, εc, ε)`: the local saving
  `Q^{-c_4Θ}` at `Q = N^ε`, `N = Y^{ζ_g}`, together with the sampling error `C Y^{-c_err}`, is
  converted into `Y^{-sΘ}` with `s = min(ζ_1 ε c, ζ_2 ε c, 4 c_err)`, then into `Z^{-κΘ}` at the
  dyadic scale `Z` with `κ = min(1, b s / 2)`; the final exponent is `κ/4`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

namespace COst

open GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

set_option maxHeartbeats 1000000 in
/-- Paper: c:ostrowski-character (proof), the Type I and averaged Type II local savings,
uniform in the shifts, the frequencies, the twist and the distinguished copy. -/
theorem costx_box_bounds {a : ℕ → ℕ} {A : ℕ} (hba : Bounded a A) (hdens : DensityCondition a A)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 ∧ 1 ≤ Z₀ ∧
      CNegBoxBounds (costxScore a) (dAlpha a A) P S k bexp κ Cb Z₀ := by
  obtain ⟨bexp, hb0, hb1, ζ₁, ζ₂, hζ₁, hζ₂, υ, Lstar, sB, C1, hυ, hL, ε₁, hε₁, hs⟩ :=
    costs_sampling a A hba P hPint hP1 hlead S hS hS1 k
  -- the local theorem for every shape
  have hlI := fun j : Fin S.card => costx_box_of_local hba hdens
    (costsShape P.natDegree hP1 1 (Or.inl rfl) S.card j υ Lstar sB C1 hυ hL) k
  have hlII := fun j : Fin S.card => costx_box_of_local hba hdens
    (costsShape P.natDegree hP1 2 (Or.inr rfl) S.card j υ Lstar sB C1 hυ hL) k
  choose ε₀I hε₀I hlocI using hlI
  choose ε₀II hε₀II hlocII using hlII
  -- the fixed exponent ε
  set ea : Fin S.card → ℝ := fun j => min (ε₀I j) (ε₀II j) with hea
  have ha0 : ∀ j, 0 < ea j := fun j => lt_min (hε₀I j) (hε₀II j)
  set ε : ℝ := 1 / (1 / ε₁ + ∑ j, 1 / ea j) / 2 with hεdef
  have hε1' : 0 < 1 / ε₁ := one_div_pos.mpr hε₁
  have hεpos : 0 < ε := by
    have := cchar_inv_sum_pos ea ha0 hε1'; rw [hεdef]; positivity
  have hεa : ∀ j, ε < ea j := fun j => by
    have := cchar_inv_sum_le ea ha0 hε1' j; rw [hεdef]; linarith [ha0 j]
  have hεI : ∀ j, ε < ε₀I j := fun j => (hεa j).trans_le (min_le_left _ _)
  have hεII : ∀ j, ε < ε₀II j := fun j => (hεa j).trans_le (min_le_right _ _)
  have hεε₁ : ε < ε₁ := by
    have := cchar_inv_sum_le_inv ea ha0 hε1'
    rw [one_div_one_div] at this; rw [hεdef]; linarith
  choose CI c₄I N₀I hc₄I hbI using fun j => hlocI j ε hεpos (hεI j)
  choose CII c₄II N₀II hc₄II hbII using fun j => hlocII j ε hεpos (hεII j)
  obtain ⟨Cerr, cerr, X₀, hcerr, hsX⟩ := hs ε hεpos hεε₁
  -- uniform local constants
  set Cl : ℝ := ∑ j, |CI j| + ∑ j, |CII j| with hCl
  set cm : Fin S.card → ℝ := fun j => min (c₄I j) (c₄II j) with hcm
  have hcm0 : ∀ j, 0 < cm j := fun j => lt_min (hc₄I j) (hc₄II j)
  set cl : ℝ := 1 / (1 + ∑ j, 1 / cm j) with hcldef
  have hcl0 : 0 < cl := cchar_inv_sum_pos cm hcm0 one_pos
  have hclI : ∀ j, cl ≤ c₄I j :=
    fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_left _ _)
  have hclII : ∀ j, cl ≤ c₄II j :=
    fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_right _ _)
  set Nl : ℝ := ∑ j, |N₀I j| + ∑ j, |N₀II j| with hNl
  have hCl0 : 0 ≤ Cl := add_nonneg (cchar_abs_sum_nonneg _) (cchar_abs_sum_nonneg _)
  have hCIl : ∀ j, CI j ≤ Cl := fun j => (cchar_le_abs_sum CI j).trans
    (le_add_of_nonneg_right (cchar_abs_sum_nonneg _))
  have hCIIl : ∀ j, CII j ≤ Cl := fun j => (cchar_le_abs_sum CII j).trans
    (le_add_of_nonneg_left (cchar_abs_sum_nonneg _))
  have hNIl : ∀ j, N₀I j ≤ Nl := fun j => (cchar_le_abs_sum N₀I j).trans
    (le_add_of_nonneg_right (cchar_abs_sum_nonneg _))
  have hNIIl : ∀ j, N₀II j ≤ Nl := fun j => (cchar_le_abs_sum N₀II j).trans
    (le_add_of_nonneg_left (cchar_abs_sum_nonneg _))
  -- exponents and constants
  set s : ℝ := min (ζ₁ * ε * cl) (min (ζ₂ * ε * cl) (4 * cerr)) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ ζ₁ * ε * cl := min_le_left _ _
  have hs2 : s ≤ ζ₂ * ε * cl := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 4 * cerr := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := min 1 (bexp / 2 * s) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκs : κ ≤ bexp / 2 * s := min_le_right _ _
  set Cb : ℝ := Cl + 2 * |Cerr| with hCbdef
  set t : ℝ := min ζ₁ ζ₂ * (bexp / 2) with htdef
  have ht0 : 0 < t := by positivity
  set Z₀ : ℝ := max (max 1 X₀) (max ((2 : ℝ) ^ (2 / bexp)) (max 1 Nl ^ (1 / t))) with hZ₀def
  refine ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, le_max_of_le_left (le_max_left _ _), ?_⟩
  intro Z hZ b θ Q₀ hQ₀ jstar
  rw [costx_cnegF_eq]
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans ((le_max_left _ _).trans hZ)
  have hZX : X₀ ≤ Z := (le_max_right _ _).trans ((le_max_left _ _).trans hZ)
  have hZ2 : (2 : ℝ) ^ (2 / bexp) ≤ Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hZN : max 1 Nl ^ (1 / t) ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  have hZ0 : 0 < Z := by linarith
  have hZb2 : (2 : ℝ) ≤ Z ^ (bexp / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hZ2 (by positivity : (0 : ℝ) ≤ bexp / 2)
    rwa [← Real.rpow_mul (by norm_num), show 2 / bexp * (bexp / 2) = 1 by field_simp,
      Real.rpow_one] at h
  set Θ : ℝ := distZ ((dAlpha a A : ℝ) * θ (ccharEnum S jstar)) ^ 2 with hΘdef
  have hΘ0 : 0 ≤ Θ := cchar_distZ_sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := cchar_distZ_sq_le _
  obtain ⟨hsI, hsII⟩ := hsX Z hZX b θ Q₀ hQ₀ jstar
  -- from `Y ≥ Z^{b/2}` to the saving at scale `Z`
  have hscale : ∀ Y : ℝ, Z ^ (bexp / 2) ≤ Y → Y ^ (-(s * Θ)) ≤ Z ^ (-(κ * Θ)) := by
    intro Y hY
    refine (cchar_rpow_scale hZ0 hY (by positivity)).trans ?_
    exact cchar_rpow_neg_mono hZ1
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκs hΘ0)
  have hZbge1 : 1 ≤ Z ^ (bexp / 2) := by linarith
  refine ⟨?_, ?_⟩
  · -- Type I
    intro m hm1 hm J
    have hY := cchar_typeI_length hZ1 hb0 hb1 hm1 hm
    have hY1 : 1 ≤ Z / m := hZbge1.trans hY
    have hN := cchar_N_large hZ1 hb0 hζ₁ ht0 (show t ≤ bexp / 2 * ζ₁ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hY hZN
    have hrep := hsI m hm1 hm J
    have hbox : ‖∑ y ∈ J.indices, costsF a P S b θ Q₀ (m * y)‖ ≤
        Z / m * (CI jstar * costlQ ε ((Z / m) ^ ζ₁) ^ (-(c₄I jstar * Θ)) +
          Cerr * (Z / m) ^ (-cerr)) :=
      hbI jstar ((Z / m) ^ ζ₁) ((hNIl jstar).trans ((le_max_right _ _).trans hN)) θ
        (ccharEnum S) (Z / m) _ J.indices _ (by linarith) hrep
    have hconv := costx_box_convert (ε := ε) hY1 hζ₁.le hεpos.le (hclI jstar) (hCIl jstar)
      hCl0 hΘ0 hs1
    have herr := cchar_err_convert hY1 hΘ0 hΘ1 hs0.le hs3
    have hsc := hscale _ hY
    have hcerr' : Cerr * (Z / m) ^ (-cerr) ≤ |Cerr| * (Z / m) ^ (-(s * Θ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left herr (abs_nonneg _))
    refine hbox.trans ?_
    have hCb0 : 0 ≤ Cl + |Cerr| := by positivity
    have hzm : 0 ≤ Z / m := by linarith
    have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
    have hCbge : Cl + |Cerr| ≤ Cb := by rw [hCbdef]; linarith [abs_nonneg Cerr]
    calc Z / m * (CI jstar * costlQ ε ((Z / m) ^ ζ₁) ^ (-(c₄I jstar * Θ)) +
            Cerr * (Z / m) ^ (-cerr))
        ≤ Z / m * (Cl * (Z / m) ^ (-(s * Θ)) + |Cerr| * (Z / m) ^ (-(s * Θ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hconv hcerr') hzm
      _ = Z / m * ((Cl + |Cerr|) * (Z / m) ^ (-(s * Θ))) := by ring
      _ ≤ Z / m * ((Cl + |Cerr|) * Z ^ (-(κ * Θ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) hzm
      _ = (Cl + |Cerr|) * (Z / m * Z ^ (-(κ * Θ))) := by ring
      _ ≤ Cb * (Z / m * Z ^ (-(κ * Θ))) := mul_le_mul_of_nonneg_right hCbge (mul_nonneg hzm hz)
      _ = Cb * (Z / m) * Z ^ (-(κ * Θ)) := by ring
  · -- Type II
    intro interval M Y hM1 hY1 hMb hYb hMY1 hMY2
    obtain ⟨bad, hbad, e, he0, hesum, hgood⟩ := hsII M Y hM1 hY1 hMb hYb hMY1 hMY2
    have hYr := cchar_typeII_length hZ1 hb0 hZb2 hYb
    have hYr1 : (1 : ℝ) ≤ Y := hZbge1.trans hYr
    have hN := cchar_N_large hZ1 hb0 hζ₂ ht0 (show t ≤ bexp / 2 * ζ₂ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hYr hZN
    have hconv := costx_box_convert (ε := ε) hYr1 hζ₂.le hεpos.le (hclII jstar) (hCIIl jstar)
      hCl0 hΘ0 hs2
    set Lb : ℝ := Cl * (Y : ℝ) ^ (-(s * Θ)) with hLb
    have hLb0 : 0 ≤ Lb := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(s * Θ)); positivity
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hpt : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
          costsF a P S b θ Q₀ (m₁ * n) * conj (costsF a P S b θ Q₀ (m₂ * n))‖ ≤
        Y * Lb + Y * e m₁ m₂ + (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) := by
      intro m₁ hm₁ m₂ hm₂
      by_cases hbm : (m₁, m₂) ∈ bad
      · simp only [hbm, ↓reduceIte]
        have htriv := cchar_pair_trivial (fun n => costsF a P S b θ Q₀ (m₁ * n) *
            conj (costsF a P S b θ Q₀ (m₂ * n)))
          (fun n => by
            rw [← costx_cnegF_eq, norm_mul, Complex.norm_conj, cneg_norm_cnegF,
              cneg_norm_cnegF, one_mul])
          (pairCutoffInterval interval Y m₁ m₂).indices (Finset.filter_subset _ _)
        have h1 := mul_nonneg hY0 hLb0
        have h2 := mul_nonneg hY0 (he0 m₁ m₂)
        linarith
      · simp only [hbm, ↓reduceIte, add_zero]
        have hrep := hgood m₁ hm₁ m₂ hm₂ hbm (pairCutoffInterval interval Y m₁ m₂)
        have hbox : ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
            costsF a P S b θ Q₀ (m₁ * n) * conj (costsF a P S b θ Q₀ (m₂ * n))‖ ≤
            (Y : ℝ) * (CII jstar * costlQ ε ((Y : ℝ) ^ ζ₂) ^ (-(c₄II jstar * Θ)) +
              e m₁ m₂) :=
          hbII jstar ((Y : ℝ) ^ ζ₂) ((hNIIl jstar).trans ((le_max_right _ _).trans hN))
            θ (ccharEnum S) (Y : ℝ) _ _ _ (by linarith) hrep
        refine hbox.trans ?_
        rw [mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hconv hY0) _
    have hsum := Finset.sum_le_sum fun m₁ hm₁ =>
      Finset.sum_le_sum fun m₂ hm₂ => hpt m₁ hm₁ m₂ hm₂
    refine hsum.trans ?_
    simp only [Finset.sum_add_distrib] at *
    have hbadsum := cchar_bad_sum (Finset.Ico M (2 * M)) bad (Y : ℝ) (by linarith)
    have hcard : ((Finset.Ico M (2 * M)).card : ℝ) = M := by simp; omega
    have hconst : ∑ _m₁ ∈ Finset.Ico M (2 * M), ∑ _m₂ ∈ Finset.Ico M (2 * M), (Y : ℝ) * Lb =
        (M : ℝ) ^ 2 * Y * Lb := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have hesum' : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), (Y : ℝ) * e m₁ m₂ =
        Y * ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
    rw [hconst, hesum']
    have herr := cchar_err_convert hYr1 hΘ0 hΘ1 hs0.le hs3
    have hsc := hscale _ hYr
    have hYc : Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ≤
        |Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ)) := by
      have h1 : Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ≤
          |Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (Real.rpow_nonneg (by linarith) _)
      exact h1.trans (mul_le_mul_of_nonneg_left herr (by positivity))
    have hYsΘ : 0 ≤ (Y : ℝ) ^ (-(s * Θ)) := Real.rpow_nonneg hY0 _
    have htot : (M : ℝ) ^ 2 * Y * Lb +
        Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) +
        ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
          (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) ≤
        (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) := by
      have h1 : Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) :=
        mul_le_mul_of_nonneg_left (hesum.trans hYc) hY0
      have h2 : (Y : ℝ) * bad.card ≤ Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) :=
        mul_le_mul_of_nonneg_left (hbad.trans hYc) hY0
      calc (M : ℝ) ^ 2 * Y * Lb +
            Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) +
            ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
              (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0)
          ≤ (M : ℝ) ^ 2 * Y * Lb + Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) +
              Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) := by linarith
        _ = (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) := by rw [hCbdef, hLb]; ring
    refine htot.trans ?_
    have hCb0 : 0 ≤ Cb := by rw [hCbdef]; positivity
    have : (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) ≤
        (M : ℝ) ^ 2 * Y * (Cb * Z ^ (-(κ * Θ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) (by positivity)
    linarith

end COst

open COst

/-- Paper: c:ostrowski-character (Theorem "Uniform Ostrowski characters"). Under
c:ostrowski-density, for bounded partial quotients, the Ostrowski digit sum `z_α` satisfies the
character bound of master:C (i) with `D_z = d_α`, for every polynomial, set of positions and
twist degree, uniformly over the weights, intervals, progressions, shifts, frequencies and
twists. From c:ostrowski-sampling (`costs_sampling`) and c:ostrowski-local (`costm_local`),
via a:l2-bilinear and a:weight-transfer (`cneg_bound_of_box`). -/
theorem ostrowskiCharacter_holds : COstCharacterStatement := by
  intro a A hba hdens P hPint hP1 hlead S hS hS1 k
  obtain ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, -, hbb⟩ :=
    costx_box_bounds hba hdens P hPint hP1 hlead S hS hS1 (max k 1)
  exact cneg_bound_of_box hb0 hb1 hκ0 hκ1 hbb

open GelfondSarnak.Targets in
/-- Paper: c:ostrowski-character, unfolded: the bound with the Ostrowski digit sum
`z_α(P(n+j) + b_j)` written out (`z_α` of a negative argument is `z_α(0)`), for every
`j₀ ∈ S`. -/
theorem ostrowskiCharacter_explicit (a : ℕ → ℕ) (A : ℕ) (hba : Bounded a A)
    (hdens : DensityCondition a A) (P : Polynomial ℚ) (hPint : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
        ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k →
          ∀ j₀ ∈ S,
            ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
                eR (Q.eval (n : ℝ) +
                  ∑ j ∈ S, θ j * (z a (intEval P (n + j) + b j).toNat : ℝ))‖ ≤
              C * X * Real.log (2 * X) ^ 6 *
                X ^ (-(c₂ * distZ ((dAlpha a A : ℝ) * θ j₀) ^ 2)) := by
  have h := ostrowskiCharacter_holds a A hba hdens P hPint hP1 hlead S hS hS1 k
  unfold CCharScoreBound at h
  simpa only [costxScore, costsScore, Int.cast_natCast] using h

open GelfondSarnak.Targets in
/-- Paper: c:ostrowski-character in the form of the paper, with
`Θ = max_{j ∈ S} ‖d_α θ_j‖²`. -/
theorem ostrowskiCharacter_max (a : ℕ → ℕ) (A : ℕ) (hba : Bounded a A)
    (hdens : DensityCondition a A) (P : Polynomial ℚ) (hPint : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
        ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k →
          ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
              eR (Q.eval (n : ℝ) +
                ∑ j ∈ S, θ j * (z a (intEval P (n + j) + b j).toNat : ℝ))‖ ≤
            C * X * Real.log (2 * X) ^ 6 *
              X ^ (-(c₂ * S.sup' hS (fun j => distZ ((dAlpha a A : ℝ) * θ j) ^ 2))) := by
  obtain ⟨c₂, hc₂, C, hC, h⟩ :=
    ostrowskiCharacter_explicit a A hba hdens P hPint hP1 hlead S hS hS1 k
  refine ⟨c₂, hc₂, C, hC, fun X hX w cut hl hu b θ Q hQ => ?_⟩
  obtain ⟨j₀, hj₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' hS (fun j => distZ ((dAlpha a A : ℝ) * θ j) ^ 2)
  rw [hmax]
  exact h X hX w cut hl hu b θ Q hQ j₀ hj₀

end GelfondSarnak.PisotNumeration
