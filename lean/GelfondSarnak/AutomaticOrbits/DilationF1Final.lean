import GelfondSarnak.AutomaticOrbits.DilationF1Assembly
import GelfondSarnak.Transfer.PolynomialRows.LocalEpsilonControl

/-!
# The arithmetic preparation of `F1`

Paper, `appendices/integer-fixed.tex`, "Two or more positive-degree terms", case `F1`
of `b:fixed-dilation-correlation`: `dilSepModel_holds : DilSepModelStatement`.

The construction:

* the shape `globalLocalShape` of the bases with two groups (multiplier `p'` in group `0`, `p` in
  group `1`) and one label per base, a prime `ℓ_0 ∣ q_*` (`minFac`), the fixed parameters
  `dilF1Fixed` (copy of `Transfer.polynomialFixed` with `β = 1/10`, `badBound = 1` and the root
  exponent capped);
* the scale `N = X^τ`, `τ = 1/(2(c_M + 3))` with the modulus exponent `c_M` of
  `Transfer.eventually_exists_polynomialGrid`, window length `(B₀ + s + 2)/τ + 3`;
* `p₀ = ℓ_0`, so that `ℓ_0 ∤ p, p'`;
* the integer polynomial `F = B P` (`Automata.exists_positive_integer_polynomial_multiple`);
* the local model at the scale `N` from `dilF1_model_at`, with test (i) from
  `dilF1_eventually_roots` and test (iii) from `dilF1_slopeTests_of_bounds`, the numerical
  inequalities `dilF1_numeric` and `dilF1_threshold_numeric`;
* the range condition from `|P(mn)| ≤ (Σ|c_i|) p^s X^s` and `dil_pow_bound`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter Polynomial
open scoped BigOperators Topology

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer TestGeometry

/-- `(ℓ^{w-1})^{s-1} ≤ N^{ρ/4}` from `ℓ^w ≤ N^{ρ/(4s)}`. -/
theorem dilF1_prec_pow_le {ℓ N ρ : ℝ} {s prec : ℕ} (hs : 1 ≤ s) (hℓ1 : 1 ≤ ℓ) (hN1 : 1 ≤ N)
    (hρ : 0 ≤ ρ) (h : ℓ ^ prec ≤ N ^ (ρ / (4 * s))) :
    (ℓ ^ (prec - 1)) ^ (s - 1) ≤ N ^ (ρ / 4) := by
  have hN0 : 0 < N := by linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : ℓ ^ (prec - 1) ≤ N ^ (ρ / (4 * s)) :=
    (pow_le_pow_right₀ hℓ1 (Nat.sub_le _ _)).trans h
  calc (ℓ ^ (prec - 1)) ^ (s - 1) ≤ (N ^ (ρ / (4 * s))) ^ (s - 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = N ^ (ρ / (4 * s) * ((s - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    _ ≤ N ^ (ρ / 4) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have hs1 : ((s - 1 : ℕ) : ℝ) ≤ s := by
          rw [Nat.cast_sub hs]; push_cast; linarith
        calc ρ / (4 * s) * ((s - 1 : ℕ) : ℝ) ≤ ρ / (4 * s) * s :=
              mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ = ρ / 4 := by field_simp

/-- The size of the inputs: `|P(mn)| ≤ (Σ|c_i|) p^s X^s` for `1 ≤ m ≤ p`, `1 ≤ n ≤ X`. -/
theorem dilF1_eval_le (P : Polynomial ℝ) {m p : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) {n X : ℝ}
    (hn : 1 ≤ n) (hnX : n ≤ X) :
    P.eval ((m : ℝ) * n) ≤
      ((∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (p : ℝ) ^ P.natDegree) *
        X ^ P.natDegree := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpR : (m : ℝ) ≤ p := by exact_mod_cast hmp
  have hy : 1 ≤ (m : ℝ) * n := one_le_mul_of_one_le_of_one_le hmR hn
  have h := dilF1_poly_abs_le P hy
  have hC : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hpow : ((m : ℝ) * n) ^ P.natDegree ≤ (p : ℝ) ^ P.natDegree * X ^ P.natDegree := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hmpR hnX (by linarith) (by positivity)) _
  calc P.eval ((m : ℝ) * n) ≤ |P.eval ((m : ℝ) * n)| := le_abs_self _
    _ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * ((m : ℝ) * n) ^ P.natDegree := h
    _ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
          ((p : ℝ) ^ P.natDegree * X ^ P.natDegree) := mul_le_mul_of_nonneg_left hpow hC
    _ = _ := by ring

end GelfondSarnak.AutomaticOrbits

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer TestGeometry

set_option maxHeartbeats 1600000 in
/-- Paper: `integer-fixed.tex`, "Two or more positive-degree terms", the arithmetic
preparation of `F1` (a case of `b:fixed-dilation-correlation`).

Choices (with `p₀ = ℓ_0`, a prime divisor of `q_*`): two groups with multipliers `m_1 = p'`,
`m_2 = p`, one label per base, the fixed parameters `dilF1Fixed` (`β = 1/10`, retained label
`(2,*)` only), the scale `N = X^τ`, `τ = 1/(2(c_M+3))`, data `(n, u_0)` with mass `1/(XR_0)`,
step `B D'(u_0+1)` (`B P = F ∈ ℤ[X]`), error `4B X^{-1/2}`.

Deviations from the paper's proof (the statement is the same):
1. ("Choose `ε_0` by the tree […], decreased to at most `λυ/10^4`"): the tree's own
   `ε = localEpsilon` is made small by capping the root exponent,
   `testPower = min(polynomialTestPower, cap)` with
   `cap = min(1/1000, ω^4, ρ/(248s), ρ/(16(41+8q_*)), ν/2)`; then `ε ≤ testPower ≤ cap`
   (`PolynomialRows.localEpsilon_le_testPower`). These are the explicit conditions used in the
   proof.
2. ("Otherwise the power is `≤ Q^{8/λ}`", "ℓ_0-part at most `O(Δ_* Q^{40+8/λ})`"): the bound
   used is `Q^{8q_*}`, resp. `Q^{40+8q_*}` (`dilF1_key`, `dilF1_key_side`): for `Q = q_*^e`,
   `ℓ_0^{ej} ≤ Q^8` forces `Q^j = q_*^{ej} ≤ Q^{8q_*}` since `q_* < ℓ_0^{q_*}`
   (`dilF1_pow_le_of_part`; the same replacement as in `dil_key_star`). The condition on `ε`
   is adjusted accordingly (`ε(41+8q_*) ≤ ρ/16`).
3. ("average `u_0 ∈ {1,…,R_0}`"): here `u_0 + 1` with `u_0 < R_0`.

Remark: the paper takes `p, p'` larger than all prime factors of the bases; the proof
only uses `ℓ_0 ∤ p, p'`, so `p₀ = ℓ_0` suffices. -/
theorem dilSepModel_holds : DilSepModelStatement := by
  intro t q hq hind sel P hPint hdeg hlc hsepP B₀ hB₀
  have hs2 : 2 ≤ P.natDegree := hsepP.1
  obtain ⟨j₁, hj₁, hj₁s, hPj⟩ := hsepP.2
  let gdata := cmpGlobalData q hq hind sel 1
  let shape := globalLocalShape gdata P.natDegree 2 hdeg (Or.inr rfl)
  have hshs : 2 ≤ shape.degree := hs2
  have hindep : ∀ a, a ≠ sel →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base sel) :=
    fun a ha => dil_independent_pairs hind a sel ha
  have hqsel : 2 ≤ shape.base sel := shape.base_ge_two sel
  obtain ⟨ℓ, hℓ, hℓq⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ shape.base sel :=
    ⟨(shape.base sel).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hℓ1R : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
  have hlam := primeProportion_pos hqsel hℓ hℓq
  have hlam1 := (primeProportion_bounds hqsel ℓ).2
  set ρ := testRho shape.degree (primeProportion (shape.base sel) ℓ) with hρdef
  set α := testAlpha shape.degree (primeProportion (shape.base sel) ℓ) with hαdef
  have hρ : 0 < ρ := testRho_pos hshs hlam
  obtain ⟨hα0, hαρ⟩ := testAlpha_bounds hshs hlam hlam1
  have hsep := baseSeparation_pos shape.base shape.base_ge_two sel hindep
  have hω := (testOmega_bounds hshs hlam hlam1 hsep).1
  set ω := testOmega shape.degree (primeProportion (shape.base sel) ℓ)
    (baseSeparation shape.base sel) with hωdef
  have hν := (testNu_bounds hshs hlam hsep).1
  set ν := testNu shape.degree (primeProportion (shape.base sel) ℓ)
    (baseSeparation shape.base sel) with hνdef
  -- the scale exponent and the window length
  set mc : ℝ := modulusConstant shape.baseCount shape.degree with hmcdef
  have hmc : 0 ≤ mc := by
    rw [hmcdef]; unfold modulusConstant degreeConstant; positivity
  set τ : ℝ := 1 / (2 * (mc + 3)) with hτdef
  have hτ : 0 < τ := by rw [hτdef]; positivity
  set windowLen : ℝ := (B₀ + (P.natDegree : ℝ) + 2) / τ + 3 with hwindef
  have hheight1 : ∀ a, bottomExponent sel shape.degree ρ α (1 / 10) a ≤ 1 :=
    fun a => dil_bottomExponent_le_one sel hshs hlam hlam1 a
  have hlength : ∀ a, bottomExponent sel shape.degree ρ α (1 / 10) a + 1 < windowLen := by
    intro a
    have h1 := hheight1 a
    have h2 : 0 < (B₀ + (P.natDegree : ℝ) + 2) / τ := by positivity
    rw [hwindef]
    linarith
  set qs : ℕ := shape.base sel with hqsdef
  have hsR : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hs2
  -- the cap of the root exponent, hence of `ε`
  let cap : ℝ := min (min (1 / 1000) (ω ^ 4))
    (min (min (ρ / (248 * (P.natDegree : ℝ))) (ρ / (16 * (41 + 8 * (qs : ℝ))))) (ν / 2))
  have hcap : 0 < cap :=
    lt_min (lt_min (by norm_num) (pow_pos hω 4))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  let fixed := dilF1Fixed shape sel ⟨0, Nat.one_pos⟩ hshs hindep hℓ hℓq windowLen cap hcap
    hlength
  let template : CmpTemplate := ⟨shape, fixed⟩
  let labels : DilSepShape template q sel :=
    { mach := fun a => a
      mach_bijective := Function.bijective_id
      base_eq := fun _ => rfl
      groups_eq := rfl
      positionCount_eq := fun _ => rfl
      reference_mach := rfl
      retained_eq := rfl }
  set ε := localEpsilon fixed with hεdef
  have hε : 0 < ε := localEpsilon_pos fixed
  have hεcap : ε ≤ cap :=
    (PolynomialRows.localEpsilon_le_testPower fixed hshs).trans (min_le_right _ _)
  have heps1000 : ε ≤ 1 / 1000 := hεcap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hepsω : ε ≤ ω ^ 4 := hεcap.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεs' : ε ≤ ρ / (248 * (P.natDegree : ℝ)) :=
    hεcap.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεq' : ε ≤ ρ / (16 * (41 + 8 * (qs : ℝ))) :=
    hεcap.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hnu : fixed.testPower ≤ ν / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε31 : 31 * ε ≤ ρ / (8 * (P.natDegree : ℝ)) := by
    rw [le_div_iff₀ (by positivity)] at hεs' ⊢
    have : 31 * ε * (8 * (P.natDegree : ℝ)) = ε * (248 * (P.natDegree : ℝ)) := by ring
    linarith
  have hεq : ε * (41 + 8 * (qs : ℝ)) ≤ ρ / 16 := by
    rw [le_div_iff₀ (by positivity)] at hεq'
    rw [le_div_iff₀ (by norm_num)]
    have : ε * (41 + 8 * (qs : ℝ)) * 16 = ε * (16 * (41 + 8 * (qs : ℝ))) := by ring
    linarith
  have hε1 : ε ≤ 1 := by linarith
  -- the integer polynomial `F = B P`
  obtain ⟨Bd, hBd, F, hF⟩ := exists_positive_integer_polynomial_multiple P
  have hBdQ : (Bd : ℚ) ≠ 0 := by exact_mod_cast hBd.ne'
  have hFcoeff : ∀ j, ((F.coeff j : ℤ) : ℚ) = (Bd : ℚ) * P.coeff j := by
    intro j
    have h := congrArg (fun f : Polynomial ℚ => f.coeff j) hF
    simp only [coeff_map, coeff_C_mul] at h
    exact h
  have hFdeg : F.natDegree = P.natDegree := by
    have h1 : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) F
    rw [← h1, hF, natDegree_C_mul hBdQ]
  have hFne : ∀ j, P.coeff j ≠ 0 → F.coeff j ≠ 0 := by
    intro j hj h0
    have h := hFcoeff j
    rw [h0, Int.cast_zero] at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact hBdQ h'
    · exact hj h'
  have hFj : F.coeff j₁ ≠ 0 := hFne j₁ hPj
  have hFs : F.coeff P.natDegree ≠ 0 := hFne _ (leadingCoeff_ne_zero.mpr
    (by rintro rfl; simp at hlc))
  set Cf : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |((F.coeff j * (j : ℤ) : ℤ) : ℝ)|
    with hCfdef
  have hCf0 : 0 ≤ Cf := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hCf : ∀ j, j ≤ P.natDegree → F.coeff j * (j : ℤ) ≠ 0 →
      (ℓ : ℝ) ^ padicValInt ℓ (F.coeff j * (j : ℤ)) ≤ Cf := by
    intro j hj hne
    refine (dil_pow_padicValInt_le hne).trans ?_
    exact Finset.single_le_sum (f := fun j : ℕ => |((F.coeff j * (j : ℤ) : ℤ) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  -- the size of the inputs
  set Pm : Polynomial ℝ := P.map (Rat.castHom ℝ) with hPmdef
  have hPm : Pm.natDegree = P.natDegree := natDegree_map _
  set Csum : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |Pm.coeff i| with hCsumdef
  have hCsum : 0 ≤ Csum := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set A : ℝ := (P.leadingCoeff : ℝ) with hAdef
  have hA : 0 < A := by rw [hAdef]; exact_mod_cast hlc
  -- the labels
  have href1 : fixed.reference.1.val = 1 := rfl
  have hlabel : ∀ label : LocalLabel shape, label.2.1 = fixed.reference.2.1 →
      label.2 = fixed.reference.2 := by
    intro label hlab
    rcases label with ⟨lg, la, lj⟩
    dsimp only at hlab
    have h1 : lj.val = 0 := Nat.lt_one_iff.mp lj.isLt
    have h2 : fixed.reference.2.2.val = 0 := Nat.lt_one_iff.mp fixed.reference.2.2.isLt
    exact Sigma.ext hlab ((Fin.heq_ext_iff (congrArg shape.positionCount hlab)).mpr
      (h1.trans h2.symm))
  have hbetaUp : (1 / 10 : ℝ) ≤ degreeConstant shape.degree := by
    unfold degreeConstant
    have h1 : (1 : ℝ) ≤ 2 ^ shape.degree := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (shape.degree : ℝ) ^ 3 :=
      one_le_pow₀ (by have : (2 : ℝ) ≤ (shape.degree : ℝ) := hsR; linarith)
    have h3 : (1 : ℝ) ≤ (shape.degree : ℝ) ^ 3 * 2 ^ shape.degree :=
      one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  set Hc : ℕ := ⌈2 / ε⌉₊ with hHcdef
  set C₁ : ℝ := 51 + 9 * (Fintype.card (LocalLabel shape) : ℝ) * ((Hc : ℝ) + 1) with hC₁def
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨ℓ, fun p p' hp hp' hℓp' hp'p => ?_⟩
  -- the multipliers
  let mult : Fin shape.groups → ℕ := dilF1Mult p p'
  have hmref : mult fixed.reference.1 = p := by
    simp only [mult, dilF1Mult, href1, ite_true]
  have hmult0 : ∀ g, 0 < mult g := by
    intro g
    simp only [mult, dilF1Mult]
    split_ifs
    · exact hp.pos
    · exact hp'.pos
  have hmultp : ∀ g, mult g ≤ p := by
    intro g
    simp only [mult, dilF1Mult]
    split_ifs <;> omega
  have hmultℓ : ∀ g, ¬ ℓ ∣ mult g := by
    intro g hd
    simp only [mult, dilF1Mult] at hd
    split_ifs at hd
    · have := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hd; omega
    · have := (Nat.prime_dvd_prime_iff_eq hℓ hp').mp hd; omega
  have hmultle : ∀ g, mult g ≤ mult fixed.reference.1 := fun g => hmref ▸ hmultp g
  have hmultne : ∀ g, g ≠ fixed.reference.1 → mult g ≠ mult fixed.reference.1 := by
    intro g hg
    rw [hmref]
    have hgv : g.val ≠ 1 := fun h => hg (Fin.ext (h.trans href1.symm))
    simp only [mult, dilF1Mult, hgv, ite_false]
    omega
  -- the eventual properties of the scale `N`
  have hgridEv := eventually_exists_polynomialGrid fixed hshs hindep hℓ hℓq hε heps1000 hepsω
    le_rfl hbetaUp (fun _ => rfl)
  have hretEv := eventually_polynomialGrid_return_factorization fixed hshs hindep hℓ hℓq hε hepsω
    le_rfl (fun _ => rfl)
  have hrootEv := dilF1_eventually_roots fixed hshs hindep hℓ hℓq hA hε heps1000 hnu mult hmult0
    p hmultp
  have hradixEv := eventual_family_radix_bounds shape.base shape.base_ge_two sel hε
  have hpowEv : ∀ (c e : ℝ), 0 < e → ∀ᶠ N : ℝ in atTop, c ≤ N ^ e :=
    fun c e he => (tendsto_rpow_atTop he).eventually (eventually_ge_atTop c)
  have hpowEv' : ∀ (c e : ℝ), 0 < e → ∀ᶠ N : ℝ in atTop, c < N ^ e :=
    fun c e he => (tendsto_rpow_atTop he).eventually (eventually_gt_atTop c)
  have hNev : ∀ᶠ N : ℝ in atTop, A ≤ N ^ (α / 1000) ∧ 2 ≤ N ∧
      4 * C₁ * (P.natDegree : ℝ) * ℓ ≤ N ^ (ρ / (8 * (P.natDegree : ℝ))) ∧
      8 * C₁ * (P.natDegree : ℝ) ≤ N ∧ 48 * C₁ ≤ N ^ (9 * ε / 2) ∧
      24 * C₁ * ℓ ≤ N ^ (ρ / 4) ∧
      2 * Cf * (p : ℝ) ^ P.natDegree * ℓ < N ^ (ρ / 16) ∧
      8 * (ℓ : ℝ) ≤ N ^ (ρ / (8 * (P.natDegree : ℝ))) ∧
      2 * (ℓ : ℝ) ≤ N ^ (ρ / (4 * (P.natDegree : ℝ))) := by
    filter_upwards [hpowEv A (α / 1000) (by positivity), eventually_ge_atTop (2 : ℝ),
      hpowEv (4 * C₁ * (P.natDegree : ℝ) * ℓ) (ρ / (8 * (P.natDegree : ℝ))) (by positivity),
      eventually_ge_atTop (8 * C₁ * (P.natDegree : ℝ)),
      hpowEv (48 * C₁) (9 * ε / 2) (by positivity),
      hpowEv (24 * C₁ * ℓ) (ρ / 4) (by positivity),
      hpowEv' (2 * Cf * (p : ℝ) ^ P.natDegree * ℓ) (ρ / 16) (by positivity),
      hpowEv (8 * (ℓ : ℝ)) (ρ / (8 * (P.natDegree : ℝ))) (by positivity),
      hpowEv (2 * (ℓ : ℝ)) (ρ / (4 * (P.natDegree : ℝ))) (by positivity)]
      with N h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hN_tend : Tendsto (fun X : ℝ => X ^ τ) atTop atTop := tendsto_rpow_atTop hτ
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((hN_tend.eventually (hgridEv.and (hretEv.and
    (hrootEv.and (hradixEv.and hNev))))).and ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_gt_atTop (Csum * (p : ℝ) ^ P.natDegree + |(0 : ℝ)| + 1))))
  refine ⟨template, labels, τ, 1 / 2, 4 * (Bd : ℝ), X₀, hτ, by norm_num, ?_⟩
  intro X hX hX2 b hb θ m₁ m₂ hm₁ hm₂ _
  obtain ⟨⟨hgridEx, hretF, hroots, hradix, hAN, hN2, e1, e2, e3, e4, e5, e6, e7⟩, hX1,
    hXlin⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  set N : ℝ := X ^ τ with hNdef
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  obtain ⟨L, grid, hL1, hLR, hlow, hret, hcommon, htarget, hmodeq, hRdiv, hsquare, hforeignM,
    hMsize, hRsize⟩ := hgridEx
  obtain ⟨_, _, hR1, hD1, hMDR, _, hMD2, _⟩ := hretF grid hlow
  -- the grid block, copied from the proof of `dilPurePowerModel_holds`
  -- (`AutomaticOrbits/DilationPurePowerModel.lean`), from the radices through `hHmax`
  have hQsel : localBaseRadix fixed ε N sel = localRadix fixed ε N :=
    polynomialGrid_selected_radix fixed ε N
  have hQa : ∀ a, N ^ (ε / 2) ≤ (localBaseRadix fixed ε N a : ℝ) ∧
      (localBaseRadix fixed ε N a : ℝ) ≤ N ^ ε ∧ 4 ≤ localBaseRadix fixed ε N a := by
    intro a
    rw [localBaseRadix_eq_repeated]
    exact ⟨(hradix a).1, (hradix a).2.1, (hradix a).2.2.1⟩
  have hQ4 : 4 ≤ localRadix fixed ε N := by rw [← hQsel]; exact (hQa sel).2.2
  have hQ2 : 2 ≤ localRadix fixed ε N := by omega
  have hQ1R : (1 : ℝ) ≤ (localRadix fixed ε N : ℝ) := by exact_mod_cast (show 1 ≤ _ by omega)
  have hQ0R : (0 : ℝ) < (localRadix fixed ε N : ℝ) := by linarith
  have hQlo : N ^ (ε / 2) ≤ (localRadix fixed ε N : ℝ) := by rw [← hQsel]; exact (hQa sel).1
  have hQhi : (localRadix fixed ε N : ℝ) ≤ N ^ ε := by rw [← hQsel]; exact (hQa sel).2.1
  let r : ℕ := primeScaleHeight ℓ N ρ
  have hRb : N ^ ρ / ℓ ≤ ((ℓ ^ r : ℕ) : ℝ) ∧ ((ℓ ^ r : ℕ) : ℝ) ≤ N ^ ρ :=
    primeScale_bounds hℓ.two_le hN1 hρ.le
  have hsle : ρ / (8 * (P.natDegree : ℝ)) ≤ ρ := div_le_self hρ.le (by linarith)
  have h1 : (ℓ : ℝ) * N ^ (-(ρ / (8 * (P.natDegree : ℝ)))) ≤ 1 / 8 := by
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hR8 : 8 ≤ N ^ ρ / ℓ := by
    rw [le_div_iff₀ hℓR]
    have := Real.rpow_le_rpow_of_exponent_le hN1 hsle
    linarith
  have hr1 : 1 ≤ r := by
    by_contra h0
    push Not at h0
    have hr0 : r = 0 := by omega
    have := hRb.1
    rw [hr0, pow_zero, Nat.cast_one] at this
    linarith
  have hRpos : 0 < ℓ ^ r := pow_pos hℓ.pos r
  have hwcop : ¬ ℓ ∣ L * (bottomLCM (polynomialBottomModuli fixed ε N) /
      polynomialBottomModuli fixed ε N sel) := by
    intro hdvd
    have hℓR' : ℓ ∣ ℓ ^ r := dvd_pow_self ℓ (by omega)
    have hmod : L * (bottomLCM (polynomialBottomModuli fixed ε N) /
        polynomialBottomModuli fixed ε N sel) % ℓ = 1 % ℓ := Nat.ModEq.of_dvd hℓR' hmodeq
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hℓ.one_lt] at hmod
    omega
  have hMbsel : polynomialBottomModuli fixed ε N sel =
      localRadix fixed ε N ^ grid.lowerHeight sel := by
    rw [hlow sel, ← hQsel]; rfl
  have hM : grid.commonModulus = L * (bottomLCM (polynomialBottomModuli fixed ε N) /
      polynomialBottomModuli fixed ε N sel) * localRadix fixed ε N ^ grid.lowerHeight sel := by
    have hdvd : polynomialBottomModuli fixed ε N sel ∣
        bottomLCM (polynomialBottomModuli fixed ε N) := Finset.dvd_lcm (Finset.mem_univ sel)
    rw [hcommon, ← hMbsel, mul_assoc, Nat.div_mul_cancel hdvd]
  have hRM : ℓ ^ r ∣ grid.commonModulus := Dvd.intro_left _ hMDR.symm
  have hlowsel : grid.lowerHeight sel = ceilingHeight (localRadix fixed ε N) N (1 / 10 + α) := by
    rw [hlow sel, hQsel]
    congr 1
    change bottomExponent sel shape.degree ρ α (1 / 10) sel = 1 / 10 + α
    unfold bottomExponent
    simp
  have hc : grid.retainedHeight + ceilingHeight (localRadix fixed ε N) N α =
      grid.lowerHeight sel := by
    have hmono : ceilingHeight (localRadix fixed ε N) N α ≤
        ceilingHeight (localRadix fixed ε N) N (1 / 10 + α) :=
      dil_ceilingHeight_mono hQ2 hN1 (show α ≤ 1 / 10 + α by linarith)
    have hret' : grid.retainedHeight = ceilingHeight (localRadix fixed ε N) N (1 / 10 + α) -
        ceilingHeight (localRadix fixed ε N) N α := hret
    rw [hret', hlowsel]
    omega
  have hforeign : ∀ a, a ≠ sel →
      ℓ ^ r * localBaseRadix fixed ε N a ^ grid.lowerHeight a ∣ grid.commonModulus := by
    intro a ha
    have h := hforeignM a ha
    have hMba : polynomialBottomModuli fixed ε N a =
        localBaseRadix fixed ε N a ^ grid.lowerHeight a := by rw [hlow a]; rfl
    rw [← hMba]
    calc ℓ ^ r * polynomialBottomModuli fixed ε N a ∣ ℓ ^ r * (grid.commonModulus / ℓ ^ r) :=
          Nat.mul_dvd_mul_left _ h
      _ = grid.commonModulus := Nat.mul_div_cancel' hRM
  have hexp : 9 * ε + α - ρ ≤ -(ρ / (8 * (P.natDegree : ℝ))) := by
    have h16 : ρ / (8 * (P.natDegree : ℝ)) ≤ ρ / 16 :=
      div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith)
    linarith
  have hsize : (localRadix fixed ε N : ℝ) ^ 8 *
      (localRadix fixed ε N : ℝ) ^ ceilingHeight (localRadix fixed ε N) N α <
      ((ℓ ^ r : ℕ) : ℝ) :=
    dil_pure_size hQ1R hQhi hN1 (dil_ceilingHeight_pow_le hQ2 hN1 hα0.le) hRb.1 hℓR h1 hexp
  have hHmax : ∀ a, grid.lowerHeight a ≤ Hc := by
    intro a
    rw [hlow a]
    refine (ceilingHeight_uniform_bound (by have := (hQa a).2.2; omega) (by linarith) hε
      (fixed.heightScale_pos a).le (hQa a).1).trans ?_
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hε.le
    have := hheight1 a
    change 2 * bottomExponent sel shape.degree ρ α (1 / 10) a ≤ 2
    linarith
  -- end of the copied grid block
  have hZ1 : 1 ≤ localOuterLength N := by
    have h := dil_outer_length_ge hN2
    have h4 : (2 : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by norm_num) hN2 2
    have h' : (1 : ℝ) ≤ (localOuterLength N : ℝ) := by linarith
    exact_mod_cast h'
  -- the precision `ℓ_0^{w}` of the root count and the level `ℓ_0^{v_0}`
  set prec : ℕ := primeScaleHeight ℓ N (ρ / (4 * (P.natDegree : ℝ))) with hprecdef
  have hprecb : N ^ (ρ / (4 * (P.natDegree : ℝ))) / ℓ ≤ ((ℓ ^ prec : ℕ) : ℝ) ∧
      ((ℓ ^ prec : ℕ) : ℝ) ≤ N ^ (ρ / (4 * (P.natDegree : ℝ))) :=
    primeScale_bounds hℓ.two_le hN1 (by positivity)
  have hprec : 1 ≤ prec := by
    rcases Nat.eq_zero_or_pos prec with h0 | h0
    · exfalso
      have h := hprecb.1
      rw [h0, pow_zero, Nat.cast_one, div_le_iff₀ hℓR] at h
      linarith
    · exact h0
  set v₀ : ℕ := primeScaleHeight ℓ N (ρ / 2) with hv₀def
  have hv₀b : N ^ (ρ / 2) / ℓ ≤ ((ℓ ^ v₀ : ℕ) : ℝ) ∧ ((ℓ ^ v₀ : ℕ) : ℝ) ≤ N ^ (ρ / 2) :=
    primeScale_bounds hℓ.two_le hN1 (by positivity)
  -- the threshold of the root count
  have hthreshold : Cf * (2 * (mult fixed.reference.1 : ℝ) ^ P.natDegree *
        (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
        (localRadix fixed ε N : ℝ) ^ ceilingHeight (localRadix fixed ε N) N α) *
        (ℓ : ℝ) ^ ((prec - 1) * (P.natDegree - 1)) < (ℓ : ℝ) ^ v₀ := by
    rw [hmref, pow_mul]
    have hW : ((ℓ : ℝ) ^ (prec - 1)) ^ (P.natDegree - 1) ≤ N ^ (ρ / 4) :=
      dilF1_prec_pow_le (by omega) hℓ1R hN1 hρ.le (by exact_mod_cast hprecb.2)
    have hV0 : N ^ (ρ / 2) / ℓ ≤ (ℓ : ℝ) ^ v₀ := by exact_mod_cast hv₀b.1
    exact dilF1_threshold_numeric hαρ hεq hℓ1R hN1 hQ1R hQhi
      (dil_ceilingHeight_pow_le hQ2 hN1 hα0.le) hCf0 (by positivity) (by positivity) hW hV0 e5
  -- the final numerical inequality of test (iii)
  have hfinal : (17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
          (Fintype.card (LocalLabel shape) : ℝ) * ((Hc : ℝ) + 1) *
            (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2) *
        ((P.natDegree : ℝ) * (1 / ((ℓ ^ prec : ℕ) : ℝ) + 1 / (localOuterLength N : ℝ))) +
      (17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
          (Fintype.card (LocalLabel shape) : ℝ) * ((Hc : ℝ) + 1) *
            (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2) *
        (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ +
          6 * ((ℓ ^ v₀ : ℕ) : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤
      fixed.badBound / (localRadix fixed ε N : ℝ) := by
    change _ ≤ 1 / _
    have hS := dil_test_count_le hQ1R (Nat.cast_nonneg (Fintype.card (LocalLabel shape)))
      (Nat.cast_nonneg Hc)
    exact dilF1_numeric (by omega) hρ hε31 (by linarith) hC₁ hℓR hN1 hQlo hQhi hQ1R hS
      hprecb.1 (dil_outer_length_ge hN2) (Nat.cast_nonneg _) hv₀b.2 hRb.1 e1 e2 e3 e4
  -- test (iii) for every data measure of the model form
  have hslopeTests : ∀ (K : ℕ), (K : ℝ) ≤ X →
      ∀ (data : LocalData template.shape (K * ℓ ^ r)),
      (∀ index, data.mass index = (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹) →
      ∀ (n₀ : ℤ) (slopes : LocalSlopes template.shape (K * ℓ ^ r) N),
      (∀ (i : Fin K) (u : Fin (ℓ ^ r)) x label,
        slopes (finProdFinEquiv (i, u)) x label =
          ((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
            ((((dilF1Mult p p' label.1 : ℕ) : ℤ) * (derivative F).eval
              (((dilF1Mult p p' label.1 : ℕ) : ℤ) * (n₀ + (i.val : ℤ) + (x.val : ℤ))) : ℤ) : ℝ)) →
      LocalSlopeTests grid data slopes := by
    intro K hKX data hmass n₀ slopes hslopes
    exact dilF1_slopeTests_of_bounds fixed grid rfl hlabel hℓq r
      (L * (bottomLCM (polynomialBottomModuli fixed ε N) / polynomialBottomModuli fixed ε N sel))
      (ceilingHeight (localRadix fixed ε N) N α) Hc hwcop hQ2 hQsel hM hc hforeign hsize hRM
      hHmax mult hmultℓ hmultle hmultne F hFdeg hj₁ hj₁s hFj hFs Cf hCf v₀ prec hprec
      hthreshold hXpos hKX data hmass n₀ slopes hslopes hZ1 hfinal
  -- the translation cost
  have hZ_ub : (localOuterLength N : ℝ) ≤ N ^ (2 : ℝ) := by
    dsimp [localOuterLength]
    have : 0 ≤ Int.floor (N ^ 2) := Int.floor_nonneg.mpr (by positivity)
    have h1' : ((Int.floor (N ^ 2)).toNat : ℝ) = (Int.floor (N ^ 2) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg this
    rw [h1']; simpa [Real.rpow_natCast] using Int.floor_le (N ^ 2)
  have hT_ub : (localInnerLength fixed ε N : ℝ) ≤ N := by
    dsimp [localInnerLength]; rw [Nat.cast_pow]
    calc (localRadix fixed ε N : ℝ) ^ 300 ≤ (N ^ ε) ^ 300 := pow_le_pow_left₀ hQ0R.le hQhi 300
      _ = N ^ (300 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      _ ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hN1 (show 300 * ε ≤ 1 by linarith)
  have hNXc : N ^ (mc + 2) ≤ X ^ (1 / 2 : ℝ) := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have key : ∀ m : ℝ, 0 ≤ m → 1 / (2 * (m + 3)) * (m + 2) ≤ 1 / 2 := by
      intro m hm
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hm]
    rw [hτdef]
    exact key mc hmc
  have hcost : 2 * ((localOuterLength N + Bd * grid.commonModulus *
        localInnerLength template.fixed (localEpsilon template.fixed) N : ℕ) : ℝ) / X ≤
      (4 * (Bd : ℝ)) * X ^ (-(1 / 2 : ℝ)) := by
    have h := dil_pure_translation_cost hmc hN1 hXpos hZ_ub hT_ub hMsize hNXc
    have hBd1 : (1 : ℝ) ≤ Bd := by exact_mod_cast hBd
    have hle : ((localOuterLength N + Bd * grid.commonModulus *
        localInnerLength fixed ε N : ℕ) : ℝ) ≤ (Bd : ℝ) * ((localOuterLength N +
          grid.commonModulus * localInnerLength fixed ε N : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right hBd1 (Nat.cast_nonneg (localOuterLength N) :
        (0 : ℝ) ≤ (localOuterLength N : ℝ))
      have e : (Bd : ℝ) * ((localOuterLength N : ℝ) +
          (grid.commonModulus : ℝ) * (localInnerLength fixed ε N : ℝ)) =
          (Bd : ℝ) * (localOuterLength N : ℝ) +
            (Bd : ℝ) * (grid.commonModulus : ℝ) * (localInnerLength fixed ε N : ℝ) := by ring
      rw [e]
      linarith only [this]
    calc 2 * ((localOuterLength N + Bd * grid.commonModulus *
          localInnerLength template.fixed (localEpsilon template.fixed) N : ℕ) : ℝ) / X ≤
        2 * ((Bd : ℝ) * ((localOuterLength N + grid.commonModulus *
          localInnerLength fixed ε N : ℕ) : ℝ)) / X :=
          div_le_div_of_nonneg_right (by linarith only [hle]) hXpos.le
      _ = (Bd : ℝ) * (2 * ((localOuterLength N + grid.commonModulus *
          localInnerLength fixed ε N : ℕ) : ℝ) / X) := by ring
      _ ≤ (Bd : ℝ) * (4 * X ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (4 * (Bd : ℝ)) * X ^ (-(1 / 2 : ℝ)) := by ring
  -- the model
  obtain ⟨model, hscale⟩ := dilF1_model_at labels (by omega) rfl
    (by show 1 ≤ max 1 1; exact le_max_right _ _) (by show (1 : ℝ) ≤ 2; norm_num) hBd hF
    hp.pos hp'.pos hXpos hN2 le_rfl grid r hRsize hMDR hMD2 hD1
    (fun datum hlead hreturn => hroots grid hlow htarget datum hlead hreturn hAN)
    hslopeTests hcost b θ m₁ m₂ hm₁ hm₂
  refine ⟨model, fun label n hn => ?_⟩
  rw [hscale]
  -- the full ranges dominate the inputs
  have hXN : X ^ (B₀ + (P.natDegree : ℝ) + 1) ≤ N ^ fixed.windowLength := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    change B₀ + (P.natDegree : ℝ) + 1 ≤ τ * windowLen
    have h : τ * ((B₀ + (P.natDegree : ℝ) + 2) / τ) = B₀ + (P.natDegree : ℝ) + 2 := by
      field_simp
    rw [hwindef, mul_add, h]
    linarith
  have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hm₂
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hm₁.trans (Finset.mem_Icc.mp hn).1
  have hm1 : 1 ≤ dilSepMultiplier p p' label := by
    unfold dilSepMultiplier; split_ifs
    · exact hp.one_lt.le
    · exact hp'.one_lt.le
  have hmp : dilSepMultiplier p p' label ≤ p := by
    unfold dilSepMultiplier; split_ifs <;> omega
  have hu := dilF1_eval_le Pm hm1 hmp hn1 hnX
  rw [hPm] at hu
  have h := dil_pow_bound (c := 0) hX1 hB₀ (by positivity) hu (hb (labels.mach label.2.1)) hXlin
  have hup := dil_window_le_upper (epsilon := ε) fixed hN1 label.2.1
    (by have := (hQa label.2.1).2.2; omega)
  change (dilShiftPoly P (dilSepMultiplier p p' label) (b (labels.mach label.2.1))).eval
      (((n : ℤ) : ℝ)) < _
  rw [Int.cast_natCast]
  unfold dilShiftPoly
  simp only [eval_add, eval_comp, eval_mul, eval_C, eval_X]
  rw [zero_add] at h
  exact h.trans_le (hXN.trans hup)

end GelfondSarnak.AutomaticOrbits
