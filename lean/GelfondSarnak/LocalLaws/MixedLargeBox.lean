import GelfondSarnak.LocalLaws.MixedLargeInterfaces
import GelfondSarnak.PisotNumeration.COstXMain

/-!
# Mixed character bounds: the box bounds from sampling and local estimates

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`, paragraph "Arithmetic transfer",
first sentences: "Use the smaller `κ_0` over `g = 1, 2` and put
`ρ = min(1, ε, 7υ, εκ_0 D_*²)`. By (`cllt:jointtrans`) and the bounds above the interval Type I
sum is `O(Y N^{-ρ})` and the sum over Type II pairs of the maximum interval correlation modulus is
`O(M² Y N^{-ρ})`. Indeed each exceptional cost above including square-grid errors is bounded by
these scales after averaging over pairs, and `Q ≫ N^ε`."

* `mixed_box_assemble`: generic conversion of per-box savings `C (Y^ζ)^{-s_0 Θ}` plus a
  power-small error into the dyadic box bounds `MixedBoxBounds` at the scale `Z`, uniformly in a
  family of defects (adapted from the second half of `PisotNumeration.COst.costx_box_bounds`).
* `mixedZ_box_of_local`, `mixedQ_box_of_local`: one box, from the local statements and a local
  representation (adapted from `PisotNumeration.COst.costx_box_of_local`).
* `mixedBoxBoundsZ_of`, `mixedBoxBoundsQ_of`, `mixedBoxBounds_of`: the two parts of
  `MixedBoxBoundsStatement` from the interfaces of `MixedLargeInterfaces`.

## Deviation from the paper

As in `PisotNumeration.COst.costx_box_bounds`, the saving exponent is not the paper's explicit `ρ`: the
local saving `Q^{-c Θ}` and the sampling error `C Y^{-c_err}` are converted into `Y^{-sΘ}` with
`s = min(ζ_1 s_0, ζ_2 s_0, 4 c_err)`, `s_0 = ε c`, then into `Z^{-κΘ}`, `κ = min(1, bs/2)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

/-! ## Elementary facts -/

theorem mixed_norm_mixedPhase (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (n : ℕ) :
    ‖mixedPhase P q Sz S θ α D n‖ = 1 :=
  cchar_norm_eR _

/-- The enumeration of a finite set hits each element at its `equivFin` index. -/
theorem mixed_ccharEnum_equivFin (S : Finset ℕ) {j : ℕ} (hj : j ∈ S) :
    ccharEnum S (S.equivFin ⟨j, hj⟩) = j := by
  simp [ccharEnum]

/-- `q^{⌊ε log_q N⌋} ≥ N^ε / q`. -/
theorem mixedQRadix_ge {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N) :
    N ^ ε / q ≤ (mixedQRadix q ε N : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by linarith
  set u : ℝ := ε * Real.logb (q : ℝ) N with hu
  have hu0 : 0 ≤ u := mul_nonneg hε.le (Real.logb_nonneg hq1 hN)
  have hfl : u - 1 ≤ (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
  have hNe : N ^ ε = (q : ℝ) ^ u := by
    rw [hu, mul_comm ε, Real.rpow_mul hq0.le, Real.rpow_logb hq0 hq1.ne' (by linarith)]
  unfold mixedQRadix
  rw [hNe, Nat.cast_pow, ← Real.rpow_natCast, div_le_iff₀ hq0]
  calc (q : ℝ) ^ u = (q : ℝ) ^ (u - 1) * (q : ℝ) := by
        rw [Real.rpow_sub hq0, Real.rpow_one, div_mul_cancel₀ _ hq0.ne']
    _ ≤ (q : ℝ) ^ (⌊u⌋₊ : ℝ) * q :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1.le hfl) hq0.le

theorem mixedQRadix_pos {q : ℕ} (hq : 2 ≤ q) (ε N : ℝ) : 0 < (mixedQRadix q ε N : ℝ) := by
  unfold mixedQRadix
  have : 0 < q ^ ⌊ε * Real.logb (q : ℝ) N⌋₊ := pow_pos (by omega) _
  exact_mod_cast this

/-- The case-Q scale against `N^ε`: `Q^{-a} ≤ q^{c} (N^ε)^{-a}` for `0 ≤ a ≤ c`. -/
theorem mixedQRadix_rpow_le {q : ℕ} (hq : 2 ≤ q) {ε N a c : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    (ha : 0 ≤ a) (hac : a ≤ c) :
    (mixedQRadix q ε N : ℝ) ^ (-a) ≤ (q : ℝ) ^ c * costlQ ε N ^ (-a) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hNe : 0 < N ^ ε := Real.rpow_pos_of_pos (by linarith) _
  have h1 : (mixedQRadix q ε N : ℝ) ^ (-a) ≤ (N ^ ε / q) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hNe hq0) (mixedQRadix_ge hq hε hN) (by linarith)
  have h2 : (N ^ ε / q) ^ (-a) = (q : ℝ) ^ a * (N ^ ε) ^ (-a) := by
    rw [Real.div_rpow hNe.le hq0.le, Real.rpow_neg hq0.le, div_eq_mul_inv, inv_inv, mul_comm]
  have h3 : (q : ℝ) ^ a ≤ (q : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hq1 hac
  rw [h2] at h1
  refine h1.trans ?_
  unfold costlQ
  exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hNe.le _)

/-! ## The generic assembly at the dyadic scale -/

set_option maxHeartbeats 1000000 in
/-- Paper: `cllt:jointtree`, "Arithmetic transfer", first sentences: per-box savings
`C_l (Y^ζ)^{-s_0 Θ}` (`Θ = D_*²`, `N = Y^{ζ_g}`) for `N ≥ N_l` together with power-small sampling
errors give the dyadic box bounds `MixedBoxBounds` at every scale `Z`, uniformly in a family of
defects `D_* = defect j θ α`, `j` with `pj j`. Adapted from the second half of
`PisotNumeration.COst.costx_box_bounds`. -/
theorem mixed_box_assemble {r : ℕ} (P : Polynomial ℚ) (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (d₀ : ℕ) (pj : ℕ → Prop)
    (defect : ℕ → (ℕ → ℝ) → (Fin r → ℕ → ℝ) → ℝ)
    (hdef : ∀ j θ α, 0 ≤ defect j θ α ∧ defect j θ α ≤ 1 / 2)
    {bexp ζ₁ ζ₂ s₀ Cl Nl Cerr cerr X₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 8)
    (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂) (hs₀ : 0 < s₀) (hCl : 0 ≤ Cl) (hcerr : 0 < cerr)
    (hI : ∀ X : ℝ, X₀ ≤ X → 1 ≤ X → ∀ j, pj j → ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ),
      D.natDegree ≤ d₀ → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X ^ (2 * bexp) → Nl ≤ (X / m) ^ ζ₁ →
      ∀ J : SummationInterval (X / m),
        ‖∑ y ∈ J.indices, mixedPhase P q Sz S θ α D (m * y)‖ ≤
          X / m * (Cl * ((X / m) ^ ζ₁) ^ (-(s₀ * defect j θ α ^ 2)) +
            Cerr * (X / m) ^ (-cerr)))
    (hII : ∀ X : ℝ, X₀ ≤ X → 1 ≤ X → ∀ j, pj j → ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ),
      D.natDegree ≤ d₀ → ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) →
      X ^ bexp / 2 < (Y : ℝ) → X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      Nl ≤ (Y : ℝ) ^ ζ₂ →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            ‖∑ n ∈ J.indices, mixedPhase P q Sz S θ α D (m₁ * n) *
                conj (mixedPhase P q Sz S θ α D (m₂ * n))‖ ≤
              Y * (Cl * ((Y : ℝ) ^ ζ₂) ^ (-(s₀ * defect j θ α ^ 2)) + e m₁ m₂)) :
    ∃ κ Cb Z₀ : ℝ, 0 < κ ∧ ∀ j, pj j → MixedBoxBounds P q Sz S d₀ (defect j) bexp κ Cb Z₀ := by
  have hb4 : bexp ≤ 1 / 4 := by linarith
  set s : ℝ := min (ζ₁ * s₀) (min (ζ₂ * s₀) (4 * cerr)) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ ζ₁ * s₀ := min_le_left _ _
  have hs2 : s ≤ ζ₂ * s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 4 * cerr := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := min 1 (bexp / 2 * s) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκs : κ ≤ bexp / 2 * s := min_le_right _ _
  set Cb : ℝ := Cl + 2 * |Cerr| with hCbdef
  set t : ℝ := min ζ₁ ζ₂ * (bexp / 2) with htdef
  have ht0 : 0 < t := by positivity
  set Z₀ : ℝ := max (max 1 X₀) (max ((2 : ℝ) ^ (2 / bexp)) (max 1 Nl ^ (1 / t))) with hZ₀def
  refine ⟨κ, Cb, Z₀, hκ0, fun j hj => ?_⟩
  intro Z hZ θ α D hD
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans ((le_max_left _ _).trans hZ)
  have hZX : X₀ ≤ Z := (le_max_right _ _).trans ((le_max_left _ _).trans hZ)
  have hZ2 : (2 : ℝ) ^ (2 / bexp) ≤ Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hZN : max 1 Nl ^ (1 / t) ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  have hZ0 : 0 < Z := by linarith
  have hZb2 : (2 : ℝ) ≤ Z ^ (bexp / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hZ2 (by positivity : (0 : ℝ) ≤ bexp / 2)
    rwa [← Real.rpow_mul (by norm_num), show 2 / bexp * (bexp / 2) = 1 by field_simp,
      Real.rpow_one] at h
  set Θ : ℝ := defect j θ α ^ 2 with hΘdef
  have hΘ0 : 0 ≤ Θ := sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := by
    obtain ⟨h0, h1⟩ := hdef j θ α
    rw [hΘdef]; nlinarith
  -- from `Y ≥ Z^{b/2}` to the saving at scale `Z`
  have hscale : ∀ Y : ℝ, Z ^ (bexp / 2) ≤ Y → Y ^ (-(s * Θ)) ≤ Z ^ (-(κ * Θ)) := by
    intro Y hY
    refine (cchar_rpow_scale hZ0 hY (by positivity)).trans ?_
    exact cchar_rpow_neg_mono hZ1
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκs hΘ0)
  have hZbge1 : 1 ≤ Z ^ (bexp / 2) := by linarith
  -- the local saving at `N = Y^ζ`
  have hconv : ∀ {Y ζ : ℝ}, 1 ≤ Y → 0 ≤ ζ → s ≤ ζ * s₀ →
      Cl * (Y ^ ζ) ^ (-(s₀ * Θ)) ≤ Cl * Y ^ (-(s * Θ)) := by
    intro Y ζ hY hζ hsζ
    have hY0 : 0 ≤ Y := by linarith
    rw [← Real.rpow_mul hY0, show ζ * -(s₀ * Θ) = -(ζ * s₀ * Θ) by ring]
    refine mul_le_mul_of_nonneg_left (cchar_rpow_neg_mono hY ?_) hCl
    exact mul_le_mul_of_nonneg_right hsζ hΘ0
  refine ⟨?_, ?_⟩
  · -- Type I
    intro m hm1 hm J
    have hY := cchar_typeI_length hZ1 hb0 hb4 hm1 hm
    have hY1 : 1 ≤ Z / m := hZbge1.trans hY
    have hN := cchar_N_large hZ1 hb0 hζ₁ ht0 (show t ≤ bexp / 2 * ζ₁ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hY hZN
    have hbox := hI Z hZX hZ1 j hj θ α D hD m hm1 hm ((le_max_right _ _).trans hN) J
    have hc := hconv (ζ := ζ₁) hY1 hζ₁.le hs1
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
    calc Z / m * (Cl * ((Z / m) ^ ζ₁) ^ (-(s₀ * Θ)) + Cerr * (Z / m) ^ (-cerr))
        ≤ Z / m * (Cl * (Z / m) ^ (-(s * Θ)) + |Cerr| * (Z / m) ^ (-(s * Θ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hc hcerr') hzm
      _ = Z / m * ((Cl + |Cerr|) * (Z / m) ^ (-(s * Θ))) := by ring
      _ ≤ Z / m * ((Cl + |Cerr|) * Z ^ (-(κ * Θ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) hzm
      _ = (Cl + |Cerr|) * (Z / m * Z ^ (-(κ * Θ))) := by ring
      _ ≤ Cb * (Z / m * Z ^ (-(κ * Θ))) := mul_le_mul_of_nonneg_right hCbge (mul_nonneg hzm hz)
      _ = Cb * (Z / m) * Z ^ (-(κ * Θ)) := by ring
  · -- Type II
    intro interval M Y hM1 hY1 hMb hYb hMY1 hMY2
    have hYr := cchar_typeII_length hZ1 hb0 hZb2 hYb
    have hYr1 : (1 : ℝ) ≤ Y := hZbge1.trans hYr
    have hN := cchar_N_large hZ1 hb0 hζ₂ ht0 (show t ≤ bexp / 2 * ζ₂ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hYr hZN
    obtain ⟨bad, hbad, e, he0, hesum, hgood⟩ := hII Z hZX hZ1 j hj θ α D hD M Y hM1 hY1 hMb hYb
      hMY1 hMY2 ((le_max_right _ _).trans hN)
    have hc := hconv (ζ := ζ₂) hYr1 hζ₂.le hs2
    set Lb : ℝ := Cl * (Y : ℝ) ^ (-(s * Θ)) with hLb
    have hLb0 : 0 ≤ Lb := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(s * Θ)); positivity
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hpt : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
          mixedPhase P q Sz S θ α D (m₁ * n) * conj (mixedPhase P q Sz S θ α D (m₂ * n))‖ ≤
        Y * Lb + Y * e m₁ m₂ + (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) := by
      intro m₁ hm₁ m₂ hm₂
      by_cases hbm : (m₁, m₂) ∈ bad
      · simp only [hbm, ↓reduceIte]
        have htriv := cchar_pair_trivial (fun n => mixedPhase P q Sz S θ α D (m₁ * n) *
            conj (mixedPhase P q Sz S θ α D (m₂ * n)))
          (fun n => by
            rw [norm_mul, Complex.norm_conj, mixed_norm_mixedPhase, mixed_norm_mixedPhase,
              one_mul])
          (pairCutoffInterval interval Y m₁ m₂).indices (Finset.filter_subset _ _)
        have h1 := mul_nonneg hY0 hLb0
        have h2 := mul_nonneg hY0 (he0 m₁ m₂)
        linarith
      · simp only [hbm, ↓reduceIte, add_zero]
        have hbox := hgood m₁ hm₁ m₂ hm₂ hbm (pairCutoffInterval interval Y m₁ m₂)
        refine hbox.trans ?_
        rw [mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hc hY0) _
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

/-! ## One box from the local statements -/

/-- Paper: `cllt:jointtree`, case Z, one box: the local statement turns every local
representation of `Y^{-1} ∑_{y ∈ J} G(y)` into `|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c_4 ‖ϑ‖²} + err)`,
`Q = N^ε`. Adapted from `PisotNumeration.COst.costx_box_of_local`. -/
theorem mixedZ_box_of_local (hL : MixedLocalStatementZ) (sh : MixedZShape) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (ϑ Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ),
          0 < Y → MixedCharLocalRepZ sh ε N k ϑ Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * costlQ ε N ^ (-(c₄ * distZ ϑ ^ 2)) + err) := by
  obtain ⟨ε₀, hε₀, hloc'⟩ := hL sh k
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨C, c₄, N₀, hc₄, hbd⟩ := hloc' ε hε hεε₀
  refine ⟨C, c₄, N₀, hc₄, fun N hN ϑ Y G J err hY hrep => ?_⟩
  obtain ⟨fr, hfr, data, hdata, tw, htw, f, hf, F, hF, hFθ, O, hO, hOc, term, hterm, hclose⟩ :=
    hrep
  have hmain := hbd N hN fr hfr data hdata tw htw f hf F hF O hO hOc
  rw [hFθ] at hmain
  set R := ∑ ι, (data.mass ι : ℂ) * term ι *
      cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P fr.grp fr.v (f ι) (mixedZLower sh ε N F O) with hR
  have hRle := (cchar_rep_sum_le data.mass data.mass_nonneg term _ hterm).trans hmain
  have hnorm : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y‖ ≤
      C * costlQ ε N ^ (-(c₄ * distZ ϑ ^ 2)) + err := by
    have := norm_add_le ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y - R) R
    rw [sub_add_cancel] at this
    linarith
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : ∑ y ∈ J, G y = (Y : ℂ) * ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hY', one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  exact mul_le_mul_of_nonneg_left hnorm hY.le

/-- Paper: `cllt:jointtree`, case Q, one box: the local statement turns every local
representation into `|∑_{y ∈ J} G(y)| ≤ Y (C q^{c_4} (N^ε)^{-c_4 ‖(q−1)α‖²} + err)`
(`Q = q^{⌊ε log_q N⌋} ≥ N^ε/q`). -/
theorem mixedQ_box_of_local (hL : MixedLocalStatementQ) (sh : MixedQShape) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (α Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ),
          0 < Y → MixedCharLocalRepQ sh ε N k α Y G J err →
          ‖∑ y ∈ J, G y‖ ≤
            Y * (C * costlQ ε N ^ (-(c₄ * distZ (((sh.q : ℝ) - 1) * α) ^ 2)) + err) := by
  obtain ⟨ε₀, hε₀, hloc'⟩ := hL sh k
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨C, c₄, N₀, hc₄, hbd⟩ := hloc' ε hε hεε₀
  refine ⟨max C 0 * (sh.q : ℝ) ^ c₄, c₄, max N₀ 1, hc₄, le_max_right _ _,
    fun N hN α Y G J err hY hrep => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨fr, hfr, data, hdata, tw, htw, f, hf, Gz, hGz, term, hterm, hclose⟩ := hrep
  have hmain := hbd N ((le_max_left _ _).trans hN) fr hfr data hdata tw htw f hf α Gz hGz
  set Θ := distZ (((sh.q : ℝ) - 1) * α) ^ 2 with hΘ
  have hΘ0 : 0 ≤ c₄ * Θ := mul_nonneg hc₄.le (sq_nonneg _)
  have hΘ1 : c₄ * Θ ≤ c₄ := by
    have := cchar_distZ_sq_le (((sh.q : ℝ) - 1) * α)
    rw [← hΘ] at this
    nlinarith
  have hrad := mixedQRadix_rpow_le sh.q_ge hε hN1 hΘ0 hΘ1
  have hmain' : ∑ ι, data.mass ι *
      ‖cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P fr.grp fr.v (f ι) (mixedQLower sh ε N α Gz)‖ ≤
      max C 0 * (sh.q : ℝ) ^ c₄ * costlQ ε N ^ (-(c₄ * Θ)) := by
    refine hmain.trans ?_
    have h0 : 0 ≤ (mixedQRadix sh.q ε N : ℝ) ^ (-(c₄ * Θ)) :=
      Real.rpow_nonneg (mixedQRadix_pos sh.q_ge ε N).le _
    calc C * (mixedQRadix sh.q ε N : ℝ) ^ (-(c₄ * Θ))
        ≤ max C 0 * (mixedQRadix sh.q ε N : ℝ) ^ (-(c₄ * Θ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max C 0 * ((sh.q : ℝ) ^ c₄ * costlQ ε N ^ (-(c₄ * Θ))) :=
          mul_le_mul_of_nonneg_left hrad (le_max_right _ _)
      _ = _ := by ring
  set R := ∑ ι, (data.mass ι : ℂ) * term ι *
      cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P fr.grp fr.v (f ι) (mixedQLower sh ε N α Gz) with hR
  have hRle := (cchar_rep_sum_le data.mass data.mass_nonneg term _ hterm).trans hmain'
  have hnorm : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y‖ ≤
      max C 0 * (sh.q : ℝ) ^ c₄ * costlQ ε N ^ (-(c₄ * Θ)) + err := by
    have := norm_add_le ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y - R) R
    rw [sub_add_cancel] at this
    linarith
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : ∑ y ∈ J, G y = (Y : ℂ) * ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hY', one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  exact mul_le_mul_of_nonneg_left hnorm hY.le

/-! ## The box bounds of cases Z and Q -/

/-- The local saving at `Q = N^ε` against the uniform constants: `C_j Q^{-c_4 Θ} ≤ C_l N^{-ε c_l Θ}`
for `C_j ≤ C_l`, `0 ≤ C_l`, `c_l ≤ c_4`, `N ≥ 1`. -/
theorem mixed_local_convert {ε N Cj Cl c₄ cl Θ : ℝ} (hN : 1 ≤ N) (hε : 0 ≤ ε) (hCj : Cj ≤ Cl)
    (hCl : 0 ≤ Cl) (hcl : cl ≤ c₄) (hΘ : 0 ≤ Θ) :
    Cj * costlQ ε N ^ (-(c₄ * Θ)) ≤ Cl * N ^ (-(ε * cl * Θ)) := by
  have hN0 : 0 ≤ N := by linarith
  have hQ : costlQ ε N ^ (-(c₄ * Θ)) = N ^ (-(ε * c₄ * Θ)) := by
    unfold costlQ
    rw [← Real.rpow_mul hN0]
    congr 1; ring
  rw [hQ]
  have h1 : N ^ (-(ε * c₄ * Θ)) ≤ N ^ (-(ε * cl * Θ)) := by
    refine cchar_rpow_neg_mono hN ?_
    have := mul_le_mul_of_nonneg_left hcl hε
    exact mul_le_mul_of_nonneg_right this hΘ
  have h0 : 0 ≤ N ^ (-(ε * c₄ * Θ)) := Real.rpow_nonneg hN0 _
  calc Cj * N ^ (-(ε * c₄ * Θ)) ≤ Cl * N ^ (-(ε * c₄ * Θ)) := mul_le_mul_of_nonneg_right hCj h0
    _ ≤ Cl * N ^ (-(ε * cl * Θ)) := mul_le_mul_of_nonneg_left h1 hCl

theorem mixed_distZ_mem (t : ℝ) : 0 ≤ distZ t ∧ distZ t ≤ 1 / 2 :=
  ⟨abs_nonneg _, abs_sub_round t⟩

/-- The one-position phase depends only on `θ_0` and `α_{00}`. -/
theorem mixed_phase_single (P : Polynomial ℚ) (q : ℕ) (θ : ℕ → ℝ) (α : Fin 1 → ℕ → ℝ)
    (D : Polynomial ℝ) (n : ℕ) :
    mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) θ α D n =
      mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ 0) (fun _ _ => α 0 0)
        D n := by
  unfold mixedPhase
  simp

set_option maxHeartbeats 1000000 in
/-- Paper: `cllt:jointtree`, "Arithmetic transfer", case Z: the box bounds of
`MixedBoxBoundsStatement` (first part) from the sampling and the local statement of case Z. The
fixed `ε` is chosen below the thresholds of the local statement for all shapes (both group counts
and every reference copy) and of the sampling; the local constants are then made uniform over the
finitely many shapes (as in `PisotNumeration.COst.costx_box_bounds`). -/
theorem mixedBoxBoundsZ_of (hS : MixedSamplingStatementZ) (hL : MixedLocalStatementZ) :
    ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
    ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
    (2 ≤ P.natDegree ∨ Sz.card = 1) → ∀ d₀ : ℕ,
      ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 8 ∧ 0 < κ ∧
        ∀ j₀ ∈ Sz, MixedBoxBounds P q Sz S d₀ (fun θ _ => distZ (θ j₀)) bexp κ Cb Z₀ := by
  intro P hPI hP1 hlead r q hq hqi Sz S hSz hSa hcase d₀
  obtain ⟨bexp, hb0, hb1, ζ₁, ζ₂, hζ₁, hζ₂, cs, ε₁, hε₁, hs⟩ :=
    hS P hPI hP1 hlead r q hq hqi Sz S hSz hSa hcase d₀
  set Su := mixedPositions Sz S with hSu
  set n := Su.card with hn
  have hlI := fun j : Fin n => mixedZ_box_of_local hL
    (mixedZShapeOf P.natDegree hP1 1 (Or.inl rfl) n (mixedZc Sz S) j cs) d₀
  have hlII := fun j : Fin n => mixedZ_box_of_local hL
    (mixedZShapeOf P.natDegree hP1 2 (Or.inr rfl) n (mixedZc Sz S) j cs) d₀
  choose ε₀I hε₀I hlocI using hlI
  choose ε₀II hε₀II hlocII using hlII
  -- the fixed exponent ε
  set ea : Fin n → ℝ := fun j => min (ε₀I j) (ε₀II j) with hea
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
  set cm : Fin n → ℝ := fun j => min (c₄I j) (c₄II j) with hcm
  have hcm0 : ∀ j, 0 < cm j := fun j => lt_min (hc₄I j) (hc₄II j)
  set cl : ℝ := 1 / (1 + ∑ j, 1 / cm j) with hcldef
  have hcl0 : 0 < cl := cchar_inv_sum_pos cm hcm0 one_pos
  have hclI : ∀ j, cl ≤ c₄I j :=
    fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_left _ _)
  have hclII : ∀ j, cl ≤ c₄II j :=
    fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_right _ _)
  set Nl : ℝ := max 1 (∑ j, |N₀I j| + ∑ j, |N₀II j|) with hNl
  have hCl0 : 0 ≤ Cl := add_nonneg (cchar_abs_sum_nonneg _) (cchar_abs_sum_nonneg _)
  have hCIl : ∀ j, CI j ≤ Cl := fun j => (cchar_le_abs_sum CI j).trans
    (le_add_of_nonneg_right (cchar_abs_sum_nonneg _))
  have hCIIl : ∀ j, CII j ≤ Cl := fun j => (cchar_le_abs_sum CII j).trans
    (le_add_of_nonneg_left (cchar_abs_sum_nonneg _))
  have hNIl : ∀ j, N₀I j ≤ Nl := fun j => (cchar_le_abs_sum N₀I j).trans
    ((le_add_of_nonneg_right (cchar_abs_sum_nonneg _)).trans (le_max_right _ _))
  have hNIIl : ∀ j, N₀II j ≤ Nl := fun j => (cchar_le_abs_sum N₀II j).trans
    ((le_add_of_nonneg_left (cchar_abs_sum_nonneg _)).trans (le_max_right _ _))
  have hNl1 : 1 ≤ Nl := le_max_left _ _
  -- the reference copy of a position of `S_z`
  have hmem : ∀ j ∈ Sz, j ∈ Su := fun j hj => Finset.mem_union_left _ hj
  obtain ⟨κ, Cb, Z₀, hκ, hbb⟩ := mixed_box_assemble P q Sz S d₀ (· ∈ Sz)
    (fun j θ _ => distZ (θ j)) (fun j θ _ => mixed_distZ_mem _) hb0 hb1 hζ₁ hζ₂
    (s₀ := ε * cl) (Cl := Cl) (Nl := Nl) (Cerr := Cerr) (cerr := cerr) (X₀ := X₀)
    (by positivity) hCl0 hcerr
    (fun X hX hX1 j hj θ α D hD m hm1 hm hNm J => by
      set jstar : Fin n := Su.equivFin ⟨j, hmem j hj⟩ with hjstar
      have hen : ccharEnum Su jstar = j := mixed_ccharEnum_equivFin Su (hmem j hj)
      obtain ⟨hTI, -⟩ := hsX X hX θ α D hD jstar (by rw [hen]; exact hj)
      have hrep := hTI m hm1 hm J
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hY0 : 0 < X / m := div_pos (by linarith) hm0
      have hbox := hbI jstar ((X / m) ^ ζ₁) ((hNIl jstar).trans hNm) _ (X / m) _ J.indices _ hY0
        hrep
      rw [hen] at hbox
      refine hbox.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hY0.le)
      exact mixed_local_convert (hNl1.trans hNm) hεpos.le (hCIl jstar) hCl0 (hclI jstar)
        (sq_nonneg _))
    (fun X hX _ j hj θ α D hD M Y hM1 hY1 hMb hYb hMY1 hMY2 hNY => by
      set jstar : Fin n := Su.equivFin ⟨j, hmem j hj⟩ with hjstar
      have hen : ccharEnum Su jstar = j := mixed_ccharEnum_equivFin Su (hmem j hj)
      obtain ⟨-, hTII⟩ := hsX X hX θ α D hD jstar (by rw [hen]; exact hj)
      obtain ⟨bad, hbad, e, he0, hesum, hgood⟩ := hTII M Y hM1 hY1 hMb hYb hMY1 hMY2
      refine ⟨bad, hbad, e, he0, hesum, fun m₁ hm₁ m₂ hm₂ hbm J => ?_⟩
      have hrep := hgood m₁ hm₁ m₂ hm₂ hbm J
      have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
      have hbox := hbII jstar ((Y : ℝ) ^ ζ₂) ((hNIIl jstar).trans hNY) _ (Y : ℝ) _ J.indices _
        hY0 hrep
      rw [hen] at hbox
      refine hbox.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hY0.le)
      exact mixed_local_convert (hNl1.trans hNY) hεpos.le (hCIIl jstar) hCl0 (hclII jstar)
        (sq_nonneg _))
  exact ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ, fun j₀ hj₀ => hbb j₀ hj₀⟩

set_option maxHeartbeats 1000000 in
/-- Paper: `cllt:jointtree`, "Arithmetic transfer", case Q: the box bounds of
`MixedBoxBoundsStatement` (second part) from the sampling and the local statement of case Q. -/
theorem mixedBoxBoundsQ_of (hS : MixedSamplingStatementQ) (hL : MixedLocalStatementQ) :
    ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ q : ℕ, 2 ≤ q → ∀ d₀ : ℕ,
      ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 8 ∧ 0 < κ ∧
        MixedBoxBounds P (fun _ : Fin 1 => q) {0} (fun _ => {0}) d₀
          (fun _ α => distZ (((q : ℝ) - 1) * α 0 0)) bexp κ Cb Z₀ := by
  intro P hPI hP1 hlead q hq d₀
  obtain ⟨bexp, hb0, hb1, ζ₁, ζ₂, hζ₁, hζ₂, cs, ε₁, hε₁, hs⟩ := hS P hPI hP1 hlead q hq d₀
  obtain ⟨εI, hεI0, hlocI⟩ := mixedQ_box_of_local hL
    (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) d₀
  obtain ⟨εII, hεII0, hlocII⟩ := mixedQ_box_of_local hL
    (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) d₀
  set ε : ℝ := min ε₁ (min εI εII) / 2 with hεdef
  have hεpos : 0 < ε := by
    have : 0 < min ε₁ (min εI εII) := lt_min hε₁ (lt_min hεI0 hεII0)
    rw [hεdef]; positivity
  have hεle : ε < min ε₁ (min εI εII) := by
    have : 0 < min ε₁ (min εI εII) := lt_min hε₁ (lt_min hεI0 hεII0)
    rw [hεdef]; linarith
  have hεε₁ : ε < ε₁ := hεle.trans_le (min_le_left _ _)
  have hεεI : ε < εI := hεle.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεεII : ε < εII := hεle.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨CI, c₄I, N₀I, hc₄I, hN₀I, hbI⟩ := hlocI ε hεpos hεεI
  obtain ⟨CII, c₄II, N₀II, hc₄II, hN₀II, hbII⟩ := hlocII ε hεpos hεεII
  obtain ⟨Cerr, cerr, X₀, hcerr, hsX⟩ := hs ε hεpos hεε₁
  set Cl : ℝ := |CI| + |CII| with hCl
  set cl : ℝ := min c₄I c₄II with hcldef
  have hcl0 : 0 < cl := lt_min hc₄I hc₄II
  set Nl : ℝ := max 1 (|N₀I| + |N₀II|) with hNl
  have hCl0 : 0 ≤ Cl := by positivity
  have hNl1 : 1 ≤ Nl := le_max_left _ _
  have hNIl : N₀I ≤ Nl :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_right _ _))
  have hNIIl : N₀II ≤ Nl :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_right _ _))
  obtain ⟨κ, Cb, Z₀, hκ, hbb⟩ := mixed_box_assemble P (fun _ : Fin 1 => q) {0} (fun _ => {0})
    d₀ (· = 0) (fun _ _ α => distZ (((q : ℝ) - 1) * α 0 0)) (fun _ _ _ => mixed_distZ_mem _)
    hb0 hb1 hζ₁ hζ₂ (s₀ := ε * cl) (Cl := Cl) (Nl := Nl) (Cerr := Cerr) (cerr := cerr)
    (X₀ := X₀) (by positivity) hCl0 hcerr
    (fun X hX hX1 j _ θ α D hD m hm1 hm hNm J => by
      obtain ⟨hTI, -⟩ := hsX X hX (θ 0) (α 0 0) D hD
      have hrep := hTI m hm1 hm J
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hY0 : 0 < X / m := div_pos (by linarith) hm0
      have hbox := hbI ((X / m) ^ ζ₁) (hNIl.trans hNm) (α 0 0) (X / m) _ J.indices _ hY0 hrep
      have hph : ∀ y, mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) θ α D (m * y) =
          mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ 0) (fun _ _ => α 0 0)
            D (m * y) := fun y => mixed_phase_single P q θ α D _
      simp only [hph]
      refine hbox.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hY0.le)
      exact mixed_local_convert (hNl1.trans hNm) hεpos.le
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hCl0 (min_le_left _ _)
        (sq_nonneg _))
    (fun X hX _ j _ θ α D hD M Y hM1 hY1 hMb hYb hMY1 hMY2 hNY => by
      obtain ⟨-, hTII⟩ := hsX X hX (θ 0) (α 0 0) D hD
      obtain ⟨bad, hbad, e, he0, hesum, hgood⟩ := hTII M Y hM1 hY1 hMb hYb hMY1 hMY2
      refine ⟨bad, hbad, e, he0, hesum, fun m₁ hm₁ m₂ hm₂ hbm J => ?_⟩
      have hrep := hgood m₁ hm₁ m₂ hm₂ hbm J
      have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
      have hbox := hbII ((Y : ℝ) ^ ζ₂) (hNIIl.trans hNY) (α 0 0) (Y : ℝ) _ J.indices _ hY0 hrep
      have hph : ∀ y, mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) θ α D y =
          mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ 0) (fun _ _ => α 0 0)
            D y := fun y => mixed_phase_single P q θ α D _
      simp only [hph]
      refine hbox.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hY0.le)
      exact mixed_local_convert (hNl1.trans hNY) hεpos.le
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hCl0 (min_le_right _ _)
        (sq_nonneg _))
  exact ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ, hbb 0 rfl⟩

/-- Paper: Sections `cllt:mixed-translation`, `cllt:mixed-tests`, `cllt:jointtree` up to
"Arithmetic transfer": `MixedBoxBoundsStatement` from the interfaces of cases Z and Q. -/
theorem mixedBoxBounds_of (hSZ : MixedSamplingStatementZ) (hLZ : MixedLocalStatementZ)
    (hSQ : MixedSamplingStatementQ) (hLQ : MixedLocalStatementQ) : MixedBoxBoundsStatement :=
  ⟨mixedBoxBoundsZ_of hSZ hLZ, mixedBoxBoundsQ_of hSQ hLQ⟩

end GelfondSarnak.LocalLaws
