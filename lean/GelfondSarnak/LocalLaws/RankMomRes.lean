import GelfondSarnak.LocalLaws.RankMomBasic
import GelfondSarnak.LocalLaws.RankMomTable
import GelfondSarnak.LocalLaws.RankMomAsymp
import GelfondSarnak.PisotResidues.ResPisotLaw
import GelfondSarnak.PisotResidues.ResRankLaw

/-!
# The smoothed resonance readout of `χ(v) = e(lz(v)/D)`

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`: "Apply Proposition
`c:pisot-resonance`, respectively Proposition `c:rank-resonance`, together with Lemmas
`c:ray-tori` and `c:table-modes`, at auxiliary parameter `u`: `H = β^u`, `R = (A₃+1)u`, and class
modulus `T₁ = H^{O(1)}`. The common coordinate is (cllt:inner-tori) `t(n) = (αn^l/T₁)_l`. Its
smoothed tables have frequencies at most `H^{C'}` […], total coefficient mass at most
`T₁(2H^{C'}+1)^{d₁}`, and mean absolute error `O(H^{−c_sm})` […]. The unweighted marker error
times `O(log X)` is absorbed in this bound, since `u ≫ log log X`." and, in "Grids and products":
"Approximate `χ(v)` separately by its resonant readout and smoothing at parameter `u` […], with
`O(H^{−c₁₇})` mean absolute error on each sample."

The resonance law (`PisotResidues.ResonanceLaw`, proved as `PisotResidues.rpis_law` and
`PisotResidues.rres_law`) gives a reading that agrees with `z(v) mod D` on success, is a function on
the torus, is constant off `H^C` hyperplanes on every class of the common torus, and fails on
`O(XH^{−c₄})` inputs. On the class `n ≡ r (mod T)` the resonance is therefore
`χ(v) = f_r(t(n))` off the failures (`rmom_chi_good`), with the piecewise constant
`f_r = 1_succ · e(l·read/D)` (`rmomChiF`, `rmom_chiF_piecewise`). Its grid Fejér mean
(`LocalLaws.rmom_modes_L1`) is the trigonometric polynomial `rmomCT` of the common torus.

* `rmom_pointRep`: the common-torus identity (c:common-torus) for every `C_{β,c}` with
  representations (from `PisotNumeration.cterm_common_torus`);
* `rmom_chi_readout`: the readout, `E_X|χ − χ̃| ≤ C_χH^{−c_χ}` on both samples, uniformly in
  `b ≥ 0` and `l`, with `|χ̃| ≤ 1`, coefficients bounded by one, `T ≤ H^C`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Filter GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotResidues
  GelfondSarnak.Targets

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:ray-tori, (c:common-torus), for every constant `C_{β,c}` (generic form of the
last part of `PisotResidues.rs_rayTori`, from `PisotNumeration.cterm_common_torus`). -/
theorem rmom_pointRep (hP : IsPisot β) (Rd : ResReading β) (Cβc : ℕ) (hC : 0 < Cβc)
    (hD₀ : 0 < Rd.D₀) : RgPointRep Rd Cβc := by
  intro P hPint hP1 w a U hrep b j u n hn
  have hM : 0 < resM β Rd.D₀ Cβc (cTermR β P.natDegree w) := by
    have hN : 1 ≤ cTermNβ β := cfprmNβ_pos hP
    exact Nat.mul_pos (Nat.mul_pos hC hD₀) (pow_pos hN _)
  obtain ⟨A, hA, hpt⟩ := cterm_common_torus (β := β) Rd.c Rd.D₀ (cTermR β P.natDegree w)
    (resM β Rd.D₀ Cβc (cTermR β P.natDegree w)) hM a U hrep P hPint j
  have hAeq : A = resRowA P j := cterm_coeffs_unique A (resRowA P j) fun n => by
    rw [← hA n, rs_rowA_identity P hPint j n]
  subst hAeq
  obtain ⟨zv, hzv⟩ := hpt (b j) u n hn
  exact ⟨zv, funext fun k => by rw [hzv k]; rfl⟩

open Classical in
/-- The class function `f_r = 1_succ · e(l·Z/D)` of the resonance on the class `n ≡ r (mod T)`
of the common torus (position `j = 0`, constant shift `b`). -/
def rmomChiF (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (b l w r : ℕ)
    (θ : Fin P.natDegree × Fin (dimP β - 1) → ℝ) : ℂ :=
  if Rd.succ P.natDegree w
      (resTorusPt Rd Cβc a U P (fun _ => b) (cTermR β P.natDegree w) 0 r θ) then
    e ((l : ℝ) * ((Rd.read P.natDegree w
      (resTorusPt Rd Cβc a U P (fun _ => b) (cTermR β P.natDegree w) 0 r θ)).val : ℝ) / Rd.Dz)
  else 0

theorem rmom_chiF_norm (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (b l w r : ℕ)
    (θ : Fin P.natDegree × Fin (dimP β - 1) → ℝ) : ‖rmomChiF Rd Cβc a U P b l w r θ‖ ≤ 1 := by
  unfold rmomChiF
  split_ifs <;> simp

open Classical in
/-- The class functions are constant off `2H^C` hyperplanes. -/
theorem rmom_chiF_piecewise (Rd : ResReading β) (Cβc : ℕ) (hpw : ResPiecewise Rd Cβc)
    {P : Polynomial ℚ} (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ a U, ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U →
      ∀ b l r : ℕ, CTermPiecewise (rmomChiF Rd Cβc a U P b l w r) (2 * (β ^ w) ^ C) := by
  obtain ⟨C, hC⟩ := hpw P hPint hP1 0
  refine ⟨C, fun w hw a U hrep b l r => ?_⟩
  obtain ⟨h1, h2⟩ := hC w hw a U hrep (fun _ => b) r
  set x := fun θ => resTorusPt Rd Cβc a U P (fun _ => b) (cTermR β P.natDegree w) 0 r θ
  have hg : CTermPiecewise (fun θ => e ((l : ℝ) *
      ((Rd.read P.natDegree w (x θ)).val : ℝ) / Rd.Dz)) ((β ^ w) ^ C) := by
    refine rg_pw_of_det h1 fun t t' h => ?_
    have h' := Nat.cast_injective h
    simp only [x] at h' ⊢
    rw [h']
  have hm := rg_pw_mul h2 hg
  rw [show 2 * (β ^ w) ^ C = (β ^ w) ^ C + (β ^ w) ^ C by ring]
  refine rg_pw_of_det hm fun t t' h => ?_
  have e1 : ∀ θ, rmomChiF Rd Cβc a U P b l w r θ =
      (if Rd.succ P.natDegree w (x θ) then (1 : ℂ) else 0) *
        e ((l : ℝ) * ((Rd.read P.natDegree w (x θ)).val : ℝ) / Rd.Dz) := by
    intro θ
    unfold rmomChiF
    split_ifs <;> simp [x]
  rw [e1, e1]
  exact h

/-- On a good input the resonance is the class function at the common-torus parameter. -/
theorem rmom_chi_good (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hDz : 0 < Rd.Dz)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) {w : ℕ}
    (hagw : ∀ v : ℕ, Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) →
      Rd.read P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) =
        ((z v : ℤ) : ZMod Rd.Dz))
    {a : Fin (dimP β) → ℤ} {U : Fin (dimP β) → Fin (dimP β - 1) → ℤ}
    (hrep : ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U) (b l n : ℕ)
    (hV : 0 ≤ intEval P n + b)
    (hsucc : Rd.succ P.natDegree w
      (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))) :
    e ((l : ℝ) * (z (intEval P n + b) : ℝ) / Rd.Dz) =
      rmomChiF Rd Cβc a U P b l w (n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w))
        (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n) := by
  classical
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hT
  obtain ⟨zv, hzv⟩ := hpt P hPint hP1 w a U hrep (fun _ => b) 0 (n % T) n
    (Nat.mod_modEq n T).symm
  simp only [Nat.add_zero] at hzv
  set V := intEval P n + b with hVdef
  set x := resTorusPt Rd Cβc a U P (fun _ => b) (cTermR β P.natDegree w) 0 (n % T)
    (cTermParam β P.natDegree T n) with hx
  have hVn : ((V : ℤ) : ℝ) = ((V.toNat : ℕ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hV]
  have hsx : Rd.succ P.natDegree w x := by
    rw [← (htor _ _ x zv).2, ← hzv]; exact hsucc
  have hread : Rd.read P.natDegree w x = ((z V : ℤ) : ZMod Rd.Dz) := by
    rw [← (htor _ _ x zv).1, ← hzv, hVn, hagw V.toNat (by rw [← hVn]; exact hsucc),
      Int.toNat_of_nonneg hV]
  unfold rmomChiF
  rw [if_pos hsx, hread]
  have hval : (((z V : ZMod Rd.Dz).val : ℕ) : ℝ) = ((z V % (Rd.Dz : ℤ) : ℤ) : ℝ) := by
    have : NeZero Rd.Dz := ⟨hDz.ne'⟩
    rw [← ZMod.val_intCast]
    push_cast; rfl
  rw [hval]
  have hD0 : (Rd.Dz : ℝ) ≠ 0 := by exact_mod_cast hDz.ne'
  have hsplit : (l : ℝ) * (z V : ℝ) / Rd.Dz =
      (l : ℝ) * ((z V % (Rd.Dz : ℤ) : ℤ) : ℝ) / Rd.Dz + (((l : ℤ) * (z V / (Rd.Dz : ℤ)) : ℤ) : ℝ) := by
    have h := Int.emod_add_mul_ediv (z V) (Rd.Dz : ℤ)
    have h' : (z V : ℝ) = ((z V % (Rd.Dz : ℤ) : ℤ) : ℝ) + (Rd.Dz : ℝ) * ((z V / (Rd.Dz : ℤ) : ℤ) : ℝ) := by
      have h2 := congrArg (Int.cast : ℤ → ℝ) h
      push_cast at h2
      linarith
    rw [h']
    push_cast
    field_simp
  rw [hsplit, e_add_int]

/-- The trigonometric polynomial `χ̃(n) = ∑_j A_{n mod T}(j) e(freq(j)·t(n))` of the common
torus. -/
def rmomCT (β : ℝ) [Fact (IsIntegral ℤ β)] (s T KF : ℕ)
    (A : ℕ → (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) → ℂ) (n : ℕ) : ℂ :=
  ∑ j, A (n % T) j * ePhase (dotR (freqF j) (cTermParam β s T n))

/-- The mean of a nonnegative function, as a weighted sum. -/
theorem rmom_plawMean_eq (ps : Bool) (X : ℝ) (f : ℕ → ℝ) :
    plawMean ps X f = (∑ n ∈ Icc 1 ⌊X⌋₊, (mainSamplingWeight ps).value n * f n) /
      (mainBaseline ⌊X⌋₊ ps : ℝ) := rfl

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: Section `cllt:pisot-inner`, "Grids and products": the smoothed resonance readout of
`χ(v) = e(lz(v)/D)` on the common torus, with mean absolute error `O(H^{−c_χ})` on both
samples, uniformly in the shift `b ≥ 0` and in `l`. -/
theorem rmom_chi_readout (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (Rd : ResReading β)
    (z : ℤ → ℤ) (hRL : ResonanceLaw Rd z) (hDz : 0 < Rd.Dz) (hD₀ : 0 < Rd.D₀)
    {P : Polynomial ℚ} (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ (Cβc C : ℕ) (Cχ cχ : ℝ), 0 < Cβc ∧ 1 ≤ C ∧ 0 < cχ ∧ ∀ᶠ X : ℝ in atTop,
      1 ≤ resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree (innerU β P.natDegree X)) ∧
      ((resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree (innerU β P.natDegree X)) : ℕ) : ℝ) ≤
        innerH β P.natDegree X ^ C ∧
      ∀ (ps : Bool) (b l : ℕ), ∃ A : ℕ → (Fin P.natDegree × Fin (dimP β - 1) →
          Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
            Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) → ℂ,
        (∀ r j, ‖A r j‖ ≤ 1) ∧
        (∀ n, ‖rmomCT β P.natDegree
          (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree (innerU β P.natDegree X)))
          (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X)) A n‖ ≤ 1) ∧
        plawMean ps X (fun n => ‖e ((l : ℝ) * (z (intEval P n + b) : ℝ) / Rd.Dz) -
          rmomCT β P.natDegree
            (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree (innerU β P.natDegree X)))
            (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X)) A n‖) ≤
          Cχ * innerH β P.natDegree X ^ (-cχ) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hd : 2 ≤ dimP β := two_le_dimP hβZ
  set s := P.natDegree with hs
  obtain ⟨Cβc, hCβc, hreps, htor, hag, hpw, hfail, -⟩ := hRL
  have hpt := rmom_pointRep hP Rd Cβc hCβc hD₀
  obtain ⟨w₀a, hw₀a⟩ := hag s
  obtain ⟨c₄, C₄, hc₄, w₀f, hfailw⟩ := hfail P hPint hP1 hlead
  obtain ⟨Cpw, hCpw⟩ := rmom_chiF_piecewise Rd Cβc hpw hPint hP1
  obtain ⟨CT, hCT⟩ := rg_T_bound hP s Rd.D₀ Cβc hD₀ hCβc
  obtain ⟨N₀, hN₀⟩ := rmom_intEval_nonneg_eventually hPint hP1 hlead
  set C : ℕ := max (max CT (⌈Cpw⌉₊ + 1)) 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCT' : CT ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCpw' : ⌈Cpw⌉₊ + 1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨Km, c0, cH, Aexp, EM, ET, hKm, hc0, hc08, hcH, hET1, -, hL1⟩ :=
    rmom_modes_L1 (β := β) s hP1 hd C hC1
  set m := s * (dimP β - 1) with hm
  set cχ : ℝ := min 1 (c₄ / 2) with hcχ
  have hcχ0 : 0 < cχ := lt_min one_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cχ : ℝ := cH + (24 * Km + 12 * N₀ + 12 * |C₄|) / Real.log 2 with hCχ
  refine ⟨Cβc, C, Cχ, cχ, hCβc, hC1, hcχ0, ?_⟩
  have hA3 : (0 : ℝ) < 1 / (100 * (cTermA3 β s + 1)) := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ), rmom_ev_H_two hβ hP1,
    rmom_ev_u_ge hβ hP1 (max (max w₀a w₀f) 1),
    rmom_ev_HX hβ hP1 ET (show (0 : ℝ) < 1 / 8 by norm_num),
    rmom_ev_HX hβ hP1 1 hA3,
    rmom_ev_HX hβ hP1 (EM + Aexp + 2) hc0,
    rmom_ev_HX hβ hP1 1 one_pos,
    rmom_ev_logH hβ hP1 (show 0 < c₄ / 2 by linarith)] with
    X hX2 hH2 hu hHET hHA3 hHc0 hHX hlogH
  set u := innerU β s X with hu_def
  set H := innerH β s X with hH_def
  have hHβ : H = β ^ u := rfl
  have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
  have huA : w₀a ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huF : w₀f ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlg1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
  set R := cTermR β s u with hR
  set T := resT β s Rd.D₀ Cβc R with hT
  have hT1 : 1 ≤ T := by
    have hN : 1 ≤ cTermNβ β := cfprmNβ_pos hP
    exact Nat.mul_pos (Nat.factorial_pos s) (Nat.mul_pos (Nat.mul_pos hCβc hD₀) (pow_pos hN _))
  have hTH : (T : ℝ) ≤ H ^ C := by
    refine (hCT u hu1).trans ?_
    rw [← hHβ]
    exact pow_le_pow_right₀ hH1 hCT'
  refine ⟨hT1, hTH, fun ps b l => ?_⟩
  obtain ⟨a, U, hrep⟩ := hreps R
  set KF := rmomKF C m H with hKF
  set f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ := fun r => rmomChiF Rd Cβc a U P b l u r
    with hf
  have hf1 : ∀ r θ, ‖f r θ‖ ≤ 1 := fun r θ => rmom_chiF_norm Rd Cβc a U P b l u r θ
  have hpiece : ∀ r < T, CTermPiecewise (f r) (H ^ C) := by
    intro r _
    refine rg_pw_mono (hCpw u hu1 a U hrep b l r) ?_
    rw [← hHβ]
    have h1 : (H : ℝ) ^ Cpw ≤ H ^ (⌈Cpw⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    have h2 : 2 * H ^ ⌈Cpw⌉₊ ≤ H ^ (⌈Cpw⌉₊ + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hH0 ⌈Cpw⌉₊]
    have h3 : H ^ (⌈Cpw⌉₊ + 1) ≤ H ^ C := pow_le_pow_right₀ hH1 hCpw'
    linarith
  -- the coefficients of the smoothed class functions
  have hexp : ∀ r, ∃ A : (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) → ℂ,
      (∀ j, ‖A j‖ ≤ 1) ∧ ∀ y, fejerApprox KF (KF + 1) (f r) y =
        ∑ j, A j * ePhase (dotR (freqF j) y) := fun r =>
    rmom_fejerApprox_expand KF (KF + 1) (Nat.succ_pos _) (hf1 r)
  choose A hA1 hAe using hexp
  refine ⟨A, hA1, ?_, ?_⟩
  · intro n
    unfold rmomCT
    rw [← hAe]
    exact norm_fejerApprox_le (lt_add_one KF) (hf1 _) _
  -- the mean absolute error
  set Fa : ℕ → ℂ := fun n => fejerApprox KF (KF + 1) (f (n % T)) (cTermParam β s T n) with hFa
  have hCTeq : ∀ n, rmomCT β s T KF A n = Fa n := fun n => by
    unfold rmomCT; rw [hFa]; simp only; rw [hAe]
  simp_rw [hCTeq]
  have hFa1 : ∀ n, ‖Fa n‖ ≤ 1 := fun n => norm_fejerApprox_le (lt_add_one KF) (hf1 _) _
  set wt : ℕ → ℝ := (mainSamplingWeight ps).value with hwt
  have hw0 : ∀ n, 0 ≤ wt n := weight_nonneg ps
  have hw1 : ∀ n, wt n ≤ 1 := weight_le_one ps
  set bad : ℕ → Prop := fun n => ¬ (N₀ ≤ n ∧ Rd.succ s u
      (cTermPt β Rd.c Rd.D₀ R ((intEval P n + b : ℤ) : ℝ))) with hbad
  have hpt1 : ∀ n, wt n * ‖e ((l : ℝ) * (z (intEval P n + b) : ℝ) / Rd.Dz) - Fa n‖ ≤
      wt n * ‖f (n % T) (cTermParam β s T n) - Fa n‖ + 2 * (if bad n then 1 else 0) := by
    intro n
    by_cases hb : bad n
    · rw [if_pos hb, mul_one]
      have h1 : ‖e ((l : ℝ) * (z (intEval P n + b) : ℝ) / Rd.Dz) - Fa n‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_e]; linarith [hFa1 n]
      have h2 : wt n * ‖e ((l : ℝ) * (z (intEval P n + b) : ℝ) / Rd.Dz) - Fa n‖ ≤ 2 := by
        calc _ ≤ 1 * 2 := mul_le_mul (hw1 n) h1 (norm_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      have h3 : 0 ≤ wt n * ‖f (n % T) (cTermParam β s T n) - Fa n‖ :=
        mul_nonneg (hw0 n) (norm_nonneg _)
      linarith
    · rw [if_neg hb, mul_zero, add_zero]
      simp only [hbad, not_not] at hb
      have hV : 0 ≤ intEval P n + b := by
        have := hN₀ n hb.1; positivity
      rw [rmom_chi_good Rd z Cβc hDz hpt htor hPint hP1 (fun v hv => hw₀a u huA v hv) hrep b l n
        hV hb.2]
  -- the bad inputs
  have hbadcard : (((Icc 1 ⌊X⌋₊).filter bad).card : ℝ) ≤ N₀ + C₄ * X * H ^ (-c₄) := by
    have hsub : (Icc 1 ⌊X⌋₊).filter bad ⊆ range N₀ ∪ (Icc 1 ⌊2 * X⌋₊).filter (fun n =>
        ¬ Rd.succ s u (cTermPt β Rd.c Rd.D₀ (cTermR β s u) ((intEval P n + b : ℤ) : ℝ))) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
      simp only [hbad, not_and_or, not_le] at hn2
      rcases hn2 with h | h
      · exact mem_union_left _ (mem_range.2 h)
      · refine mem_union_right _ (mem_filter.2 ⟨?_, h⟩)
        obtain ⟨h1, h2⟩ := mem_Icc.1 hn1
        refine mem_Icc.2 ⟨h1, h2.trans (Nat.floor_le_floor (by linarith))⟩
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h1
    have hHA : β ^ u ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β s + 1))) := by
      have hh : H ≤ H ^ 1 * (1 + Real.log (2 * X)) ^ 1 := by
        rw [pow_one, pow_one]; exact le_mul_of_one_le_right hH0.le hlg1
      exact hh.trans hHA3
    have h2 := (hfailw u huF).1 X (by linarith) hHA b
    have h3 : ((((Icc 1 ⌊X⌋₊).filter bad).card : ℕ) : ℝ) ≤ (N₀ : ℝ) +
        (((Icc 1 ⌊2 * X⌋₊).filter (fun n => ¬ Rd.succ s u
          (cTermPt β Rd.c Rd.D₀ (cTermR β s u) ((intEval P n + b : ℤ) : ℝ)))).card : ℝ) := by
      exact_mod_cast h1
    rw [← hHβ] at h2
    linarith
  -- the smoothing error
  have hmodes := hL1 X H T hX2 hH2 hT1 hTH (by
      have hh : H ^ ET ≤ H ^ ET * (1 + Real.log (2 * X)) ^ ET :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlg1)
      exact hh.trans hHET) f hf1 hpiece (mainSamplingWeight ps) hw0 1 ⌊X⌋₊
    (Nat.floor_le hX0.le)
  have hwsum : ∑ n ∈ Icc 1 ⌊X⌋₊, wt n = (mainBaseline ⌊X⌋₊ ps : ℝ) := weight_sum ps X
  set Bs : ℝ := (mainBaseline ⌊X⌋₊ ps : ℝ) with hBs
  have hBs0 : 0 < Bs := baseline_pos ps hX2
  have hBslow := rc_baseline_lower ps hX2
  have hsum : ∑ n ∈ Icc 1 ⌊X⌋₊, wt n * ‖e ((l : ℝ) * (z (intEval P n + b) : ℝ) / Rd.Dz) - Fa n‖ ≤
      cH * (H ^ (6 * C))⁻¹ * Bs + 4 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ Aexp)) +
        2 * (N₀ + C₄ * X * H ^ (-c₄)) := by
    refine (sum_le_sum fun n _ => hpt1 n).trans ?_
    rw [sum_add_distrib, ← Finset.mul_sum, ← hwsum]
    have h2 : ∑ n ∈ Icc 1 ⌊X⌋₊, (if bad n then (1 : ℝ) else 0) =
        (((Icc 1 ⌊X⌋₊).filter bad).card : ℝ) := by
      rw [sum_boole]
    rw [h2]
    have h1 : ∑ n ∈ Icc 1 ⌊X⌋₊, wt n * ‖f (n % T) (cTermParam β s T n) - Fa n‖ ≤
        cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ Icc 1 ⌊X⌋₊, wt n +
          4 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ Aexp)) := hmodes
    linarith
  -- normalization
  rw [rmom_plawMean_eq, div_le_iff₀ hBs0]
  refine hsum.trans ?_
  -- `1/Bs ≤ (6/log 2)(1 + log 2X)/X`
  have hlogX : Real.log X ≤ 1 + Real.log (2 * X) := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have hlogX0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hXB : X ≤ (6 / Real.log 2) * (1 + Real.log (2 * X)) * Bs := by
    have h0 : Real.log 2 / 6 * X ≤ Bs * Real.log X := (div_le_iff₀ hlogX0).1 hBslow
    have h1 : X ≤ (6 / Real.log 2) * Real.log X * Bs := by
      calc X = (6 / Real.log 2) * (Real.log 2 / 6 * X) := by field_simp
        _ ≤ (6 / Real.log 2) * (Bs * Real.log X) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = _ := by ring
    calc X ≤ (6 / Real.log 2) * Real.log X * Bs := h1
      _ ≤ (6 / Real.log 2) * (1 + Real.log (2 * X)) * Bs := by gcongr
  -- the three error terms
  have hHc : H ^ (-cχ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by linarith)
  have hHcpos : 0 < H ^ (-cχ) := Real.rpow_pos_of_pos hH0 _
  have hHinv : H⁻¹ ≤ H ^ (-cχ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by
      have := min_le_left (1 : ℝ) (c₄ / 2); linarith)
  have hH6 : (H ^ (6 * C))⁻¹ ≤ H ^ (-cχ) := by
    have : (H ^ (6 * C))⁻¹ ≤ H⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hH0]
      calc H = H ^ 1 := (pow_one H).symm
        _ ≤ H ^ (6 * C) := pow_le_pow_right₀ hH1 (by omega)
    exact this.trans hHinv
  have hHc4 : H ^ (-c₄) * (1 + Real.log (2 * X)) ≤ H ^ (-cχ) := by
    have h1 : H ^ (-c₄) * (1 + Real.log (2 * X)) ≤ H ^ (-c₄) * H ^ (c₄ / 2) :=
      mul_le_mul_of_nonneg_left hlogH (Real.rpow_nonneg hH0.le _)
    have h2 : H ^ (-c₄) * H ^ (c₄ / 2) = H ^ (-(c₄ / 2)) := by
      rw [← Real.rpow_add hH0]; ring_nf
    rw [h2] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hH1 ?_)
    have := min_le_right (1 : ℝ) (c₄ / 2); linarith
  -- term a
  have hXc : X ^ (1 - c0) = X * X ^ (-c0) := by
    rw [show (1 - c0) = 1 + (-c0) by ring, Real.rpow_add hX0, Real.rpow_one]
  have hta : 4 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ Aexp)) ≤
      (24 * Km / Real.log 2) * H ^ (-cχ) * Bs := by
    have hHa : H ^ (EM + 1) * (1 + Real.log (2 * X)) ^ (Aexp + 1) ≤ X ^ c0 := by
      refine le_trans ?_ hHc0
      exact mul_le_mul (pow_le_pow_right₀ hH1 (by omega)) (pow_le_pow_right₀ hlg1 (by omega))
        (by positivity) (by positivity)
    have hXc0 : 0 < X ^ c0 := Real.rpow_pos_of_pos hX0 _
    have hXinv : X ^ (-c0) = (X ^ c0)⁻¹ := Real.rpow_neg hX0.le _
    -- `H^{EM}(1+log)^{A}X^{1−c₀} ≤ H^{-1}X/(1+log)`
    have h1 : H ^ EM * (1 + Real.log (2 * X)) ^ Aexp * X ^ (-c0) ≤
        H⁻¹ * (1 + Real.log (2 * X))⁻¹ := by
      rw [hXinv]
      have : H ^ EM * (1 + Real.log (2 * X)) ^ Aexp * (H * (1 + Real.log (2 * X))) ≤ X ^ c0 := by
        refine le_trans (le_of_eq ?_) hHa
        ring
      rw [← mul_inv, mul_inv_le_iff₀ hXc0, le_inv_mul_iff₀ (by positivity)]
      linarith
    have h2 : 4 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ Aexp)) =
        4 * Km * X * (H ^ EM * (1 + Real.log (2 * X)) ^ Aexp * X ^ (-c0)) := by
      rw [hXc]; ring
    rw [h2]
    have h3 : 4 * Km * X * (H ^ EM * (1 + Real.log (2 * X)) ^ Aexp * X ^ (-c0)) ≤
        4 * Km * X * (H⁻¹ * (1 + Real.log (2 * X))⁻¹) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 4 * Km * X * (H⁻¹ * (1 + Real.log (2 * X))⁻¹) ≤
        4 * Km * ((6 / Real.log 2) * (1 + Real.log (2 * X)) * Bs) *
          (H⁻¹ * (1 + Real.log (2 * X))⁻¹) := by
      gcongr
    have h5 : 4 * Km * ((6 / Real.log 2) * (1 + Real.log (2 * X)) * Bs) *
        (H⁻¹ * (1 + Real.log (2 * X))⁻¹) = (24 * Km / Real.log 2) * H⁻¹ * Bs := by
      field_simp
      ring
    have h6 : (24 * Km / Real.log 2) * H⁻¹ * Bs ≤ (24 * Km / Real.log 2) * H ^ (-cχ) * Bs := by
      gcongr
    linarith
  -- term b
  have htb : 2 * (N₀ : ℝ) ≤ (12 * N₀ / Real.log 2) * H ^ (-cχ) * Bs := by
    have h1 : H * (1 + Real.log (2 * X)) ≤ X := by
      have := hHX; simpa using this
    have h2 : (1 : ℝ) ≤ (6 / Real.log 2) * H⁻¹ * Bs := by
      have h3 : H * (1 + Real.log (2 * X)) ≤ (6 / Real.log 2) * (1 + Real.log (2 * X)) * Bs :=
        h1.trans hXB
      have h4 : H ≤ (6 / Real.log 2) * Bs :=
        le_of_mul_le_mul_right (h3.trans_eq (by ring))
          (show 0 < 1 + Real.log (2 * X) by linarith)
      rw [mul_comm (6 / Real.log 2) H⁻¹, mul_assoc, le_inv_mul_iff₀ hH0, mul_one]
      exact h4
    have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    calc 2 * (N₀ : ℝ) = 2 * N₀ * 1 := (mul_one _).symm
      _ ≤ 2 * N₀ * ((6 / Real.log 2) * H⁻¹ * Bs) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (12 * N₀ / Real.log 2) * H⁻¹ * Bs := by ring
      _ ≤ (12 * N₀ / Real.log 2) * H ^ (-cχ) * Bs := by gcongr
  -- term c
  have htc : 2 * (C₄ * X * H ^ (-c₄)) ≤ (12 * |C₄| / Real.log 2) * H ^ (-cχ) * Bs := by
    have hHc4' : 0 ≤ H ^ (-c₄) := Real.rpow_nonneg hH0.le _
    calc 2 * (C₄ * X * H ^ (-c₄)) ≤ 2 * (|C₄| * X * H ^ (-c₄)) := by
          gcongr; exact le_abs_self _
      _ ≤ 2 * (|C₄| * ((6 / Real.log 2) * (1 + Real.log (2 * X)) * Bs) * H ^ (-c₄)) := by
          gcongr
      _ = (12 * |C₄| / Real.log 2) * (H ^ (-c₄) * (1 + Real.log (2 * X))) * Bs := by ring
      _ ≤ (12 * |C₄| / Real.log 2) * H ^ (-cχ) * Bs := by gcongr
  have hBs' : 0 ≤ Bs := hBs0.le
  have h6 : cH * (H ^ (6 * C))⁻¹ * Bs ≤ cH * H ^ (-cχ) * Bs :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH6 hcH.le) hBs'
  have hfin : Cχ * H ^ (-cχ) * Bs = cH * H ^ (-cχ) * Bs + (24 * Km / Real.log 2) * H ^ (-cχ) * Bs +
      (12 * N₀ / Real.log 2) * H ^ (-cχ) * Bs + (12 * |C₄| / Real.log 2) * H ^ (-cχ) * Bs := by
    rw [hCχ]; ring
  linarith

end GelfondSarnak.LocalLaws
