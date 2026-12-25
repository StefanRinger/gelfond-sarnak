import GelfondSarnak.AutomaticOrbits.DilationPureNumeric

/-!
# The pure-power case `s ≥ 2` of `F2`

Paper, `appendices/integer-fixed.tex`, "A pure power plus a constant", for `s ≥ 2`:
"take the same displayed parameters as in the preceding case with the tree of
§`b:window-tree` for `g = 1`, `L = 1` and `d_0 = BD'`, and a single label per base. Test (i)
reduces to `R_0^s A(k/U' + l/T_*)` […] Test (ii) holds with slope `D'(BU)'(x)` and zero residual.
For (iii) the multiplier in `G` now reduces to `kΔ_{a,h} + lΔ_*` with the same ranges and the
same valuation bound. We may and do average `u_0` as before, replacing `d_0` and the slope by
`u_0` times these quantities. The interpolation and residue counts prove (iii) with mass
`O(Q^{-1})`. There is one retained model and (iv) is empty."

The construction (`B = 1`, multiplier one, model `U(z) = A(n+z)^s`):

* the shape `globalLocalShape` of the bases with one group and one label per base, a prime
  `ℓ_0 ∣ q_*`, the fixed parameters `Transfer.polynomialFixed` with `β = 1/10` (so `h_{b,*} =
  1/10 + α`, `h_{b,a} = 2sρ`), testing exponent `υ ≤ ν`, `badBound = 1`;
* the scale `N = X^τ`, `τ = 1/(2(c_M + 3))` with the modulus exponent `c_M` of
  `Transfer.eventually_exists_polynomialGrid` (`M_0 ≤ N^{c_M}`), window length
  `(B₀ + s + 2)/τ + 3`;
* the cap `ε ≤ min(1/1000, ω^4, ρ/(8s), ρ/(2(72 + 8q_*)))` (the paper's `ε₀ ≤ λυ/10^4` is
  replaced by these explicit conditions used in the proof);
* the data: pairs `(n, u_0)`, `n ∈ [m₁, m₂]`, `u_0 < R_0`, mass `1/(X R_0)`, the polynomial
  datum of `A X^s` at center `n` with step `D'(u_0 + 1)` and return modulus `R_0`;
* test (i) from `Transfer.eventually_polynomial_typeI_roots` (coefficient `A`), test (ii) from
  `dil_pure_expansion`, test (iii) from `dil_pure_slopeTests` with the outer samples
  `ℓ_0^{j} ∣ n + x` excluded, `j = ⌊(ρ/(4s)) log_{ℓ_0} N⌋`, test (iv) empty.

Deviation in presentation (not in content): the paper averages `u_0 ∈ {1, …, R_0}`; here
`u_0 + 1` with `u_0 < R_0`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter Polynomial
open scoped BigOperators Topology

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer TestGeometry

set_option maxHeartbeats 400000 in
/-- Paper: `integer-fixed.tex`, the pure-power case `s ≥ 2` of the arithmetic
preparation of `F2`. -/
theorem dilPurePowerModel_holds : DilPurePowerModelStatement := by
  intro t q hq hind sel P hPint hdeg hlc hP B₀ hB₀
  have hs2 : 2 ≤ P.natDegree := hP.1
  obtain ⟨k, hk⟩ : ∃ k, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
  obtain ⟨A, hAR, hApos⟩ := dil_pure_leading_int hPint (Or.inl hP) hdeg hlc
  have hAR0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  let gdata := cmpGlobalData q hq hind sel 1
  let shape := globalLocalShape gdata P.natDegree 1 hdeg (Or.inl rfl)
  have hshs : 2 ≤ shape.degree := hs2
  have hindep : ∀ a, a ≠ sel →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base sel) :=
    fun a ha => dil_independent_pairs hind a sel ha
  have hqsel : 2 ≤ shape.base sel := shape.base_ge_two sel
  obtain ⟨ℓ, hℓ, hℓq⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ shape.base sel :=
    ⟨(shape.base sel).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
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
  let fixed := polynomialFixed shape sel ⟨0, Nat.one_pos⟩ hshs hindep hℓ hℓq (1 / 10) windowLen 1
    le_rfl one_pos hlength
  let model : DilTwoModel :=
    { shape := shape
      fixed := fixed
      groups_eq := rfl
      positionCount_eq := fun _ => rfl
      retained_eq := rfl }
  let labels : DilPowerShape q sel :=
    { model := model
      mach := fun a => a
      mach_bijective := Function.bijective_id
      base_eq := fun _ => rfl
      reference_mach := rfl }
  set qs : ℕ := shape.base sel with hqsdef
  have hsR : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hs2
  let cap : ℝ := min (min (1 / 1000) (ω ^ 4))
    (min (ρ / (8 * (P.natDegree : ℝ))) (ρ / (2 * (72 + 8 * (qs : ℝ)))))
  have hcap : 0 < cap :=
    lt_min (lt_min (by norm_num) (pow_pos hω 4)) (lt_min (by positivity) (by positivity))
  refine ⟨labels, cap, hcap, ?_⟩
  intro ε hε hεcap cubeCap copyCap
  have heps1000 : ε ≤ 1 / 1000 := hεcap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hepsω : ε ≤ ω ^ 4 := hεcap.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεs : ε ≤ ρ / (8 * (P.natDegree : ℝ)) :=
    hεcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεq' : ε ≤ ρ / (2 * (72 + 8 * (qs : ℝ))) :=
    hεcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεq : ε * (72 + 8 * (qs : ℝ)) ≤ ρ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hεq'
    linarith
  have hε1 : ε ≤ 1 := by linarith
  refine ⟨0, fun p p' hp hp' _ hlt => ?_⟩
  -- the eventual properties of the scale `N`
  have hbetaUp : (1 / 10 : ℝ) ≤ degreeConstant shape.degree := by
    unfold degreeConstant
    have h1 : (1 : ℝ) ≤ 2 ^ shape.degree := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (shape.degree : ℝ) ^ 3 :=
      one_le_pow₀ (by have : (2 : ℝ) ≤ (shape.degree : ℝ) := hsR; linarith)
    have h3 : (1 : ℝ) ≤ (shape.degree : ℝ) ^ 3 * 2 ^ shape.degree := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  have hgridEv := eventually_exists_polynomialGrid fixed hshs hindep hℓ hℓq hε heps1000 hepsω
    le_rfl hbetaUp (fun _ => rfl)
  have hretEv := eventually_polynomialGrid_return_factorization fixed hshs hindep hℓ hℓq hε hepsω
    le_rfl (fun _ => rfl)
  have hrootEv := eventually_polynomial_typeI_roots fixed hshs hindep hℓ hℓq hAR0 hε heps1000
    (polynomialTestPower_bounds shape sel ℓ).1
  have hradixEv := eventual_family_radix_bounds shape.base shape.base_ge_two sel hε
  have hAEv : ∀ᶠ N : ℝ in atTop, (A : ℝ) ≤ N ^ (α / 1000) :=
    (tendsto_rpow_atTop (by positivity)).eventually (eventually_ge_atTop _)
  set Hc : ℕ := ⌈2 / ε⌉₊ with hHcdef
  set C₁ : ℝ := 51 + 9 * (Fintype.card (LocalLabel shape) : ℝ) * ((Hc : ℝ) + 1) with hC₁def
  have hC₁ : 0 ≤ C₁ := by positivity
  set Dc : ℝ := ((k : ℝ) + 1) * (A : ℝ) with hDcdef
  have hDc : 0 ≤ Dc := by positivity
  have hnumEv := dil_pure_numeric_eventually (s := P.natDegree) hε hρ (by omega) hC₁ hDc hℓR
  set c0 : ℝ := (P.coeff 0 : ℝ) with hc0def
  have hN_tend : Tendsto (fun X : ℝ => X ^ τ) atTop atTop := tendsto_rpow_atTop hτ
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((hN_tend.eventually (hgridEv.and (hretEv.and
    (hrootEv.and (hradixEv.and (hAEv.and hnumEv)))))).and ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_gt_atTop (((p ^ P.natDegree : ℕ) : ℝ) * (A : ℝ) + |c0| + 1))))
  refine ⟨τ, 1 / 2, 4, X₀, hτ, by norm_num, ?_⟩
  intro X hX hX2 b hb θ m₁ m₂ hm₁ hm₂ hposP
  obtain ⟨⟨hgridEx, hretF, hroots, hradix, hAN, hN16, h1, h3, h4⟩, hX1, hXlin⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  set N : ℝ := X ^ τ with hNdef
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hN2 : 2 ≤ N := by linarith
  obtain ⟨L, grid, hL1, hLR, hlow, hret, hcommon, htarget, hmodeq, hRdiv, hsquare, hforeignM,
    hMsize, hRsize⟩ := hgridEx
  obtain ⟨_, _, hR1, hD1, hMDR, _, hMD2, _⟩ := hretF grid hlow
  have hroot := hroots grid hlow htarget
  -- the radices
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
  -- the return modulus `R_0 = ℓ_0^r`
  let r : ℕ := primeScaleHeight ℓ N ρ
  have hRb : N ^ ρ / ℓ ≤ ((ℓ ^ r : ℕ) : ℝ) ∧ ((ℓ ^ r : ℕ) : ℝ) ≤ N ^ ρ :=
    primeScale_bounds hℓ.two_le hN1 hρ.le
  have hsle : ρ / (8 * (P.natDegree : ℝ)) ≤ ρ := div_le_self hρ.le (by linarith)
  have hℓN : (ℓ : ℝ) * N ^ (-ρ) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      hℓR.le).trans h1
  have hR8 : 8 ≤ N ^ ρ / ℓ := by
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hℓN
    rw [le_div_iff₀ hℓR]
    linarith
  have hr1 : 1 ≤ r := by
    by_contra h0
    push Not at h0
    have hr0 : r = 0 := by omega
    have := hRb.1
    rw [hr0, pow_zero, Nat.cast_one] at this
    linarith
  have hRpos : 0 < ℓ ^ r := pow_pos hℓ.pos r
  have hRR : (0 : ℝ) < ((ℓ ^ r : ℕ) : ℝ) := by exact_mod_cast hRpos
  -- the unit `w = M_0/M_*` and the factorization `M_0 = w Q^{H_*}`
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
  -- the selected height `h_* = H_* - c`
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
    have h72 : 72 * ε ≤ ρ / 2 := by
      have h0 : 0 ≤ ε * (8 * (qs : ℝ)) := by positivity
      have h1' : ε * (72 + 8 * (qs : ℝ)) = 72 * ε + ε * (8 * (qs : ℝ)) := by ring
      linarith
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
  -- the data: pairs `(n, u_0)`, `n ∈ [m₁, m₂]`, `u_0 < R_0`
  let K : ℕ := m₂ + 1 - m₁
  have hKX : (K : ℝ) ≤ X := by
    have : K ≤ m₂ := by omega
    exact (Nat.cast_le.mpr this).trans hm₂
  let Dp : ℕ := grid.commonModulus / ℓ ^ r
  have hstep : ∀ u : Fin (ℓ ^ r), 1 ≤ Dp * (u.val + 1) :=
    fun u => Nat.mul_pos hD1 (Nat.succ_pos _)
  let Ptil : Polynomial ℝ := Polynomial.C (A : ℝ) * Polynomial.X ^ P.natDegree
  have hPtil : Ptil.natDegree = shape.degree :=
    natDegree_C_mul_X_pow _ _ (by exact_mod_cast hApos.ne')
  have htw : (Polynomial.C θ * Polynomial.X : Polynomial ℝ).natDegree ≤ shape.twistDegree :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  let datumOf : Fin K → Fin (ℓ ^ r) → LocalDatum shape := fun i u =>
    polynomialLocalDatum shape Ptil hPtil (fun _ => 1) (fun _ => one_ne_zero) (fun _ => 0)
      ((m₁ + i.val : ℕ) : ℝ) (Dp * (u.val + 1)) (ℓ ^ r) (hstep u) hRpos
      (Polynomial.C θ * Polynomial.X) htw
  let data : LocalData shape (K * ℓ ^ r) :=
    { mass := fun _ => (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹
      mass_nonneg := fun _ => by positivity
      datum := fun index =>
        datumOf (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2 }
  have hmassB : (∑ index : Fin (K * ℓ ^ r), data.mass index) ≤ fixed.massBound := by
    change (∑ _index : Fin (K * ℓ ^ r), (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹) ≤ 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((K * ℓ ^ r : ℕ) : ℝ) * (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹ = (K : ℝ) / X := by
      push_cast; field_simp
    rw [this, div_le_iff₀ hXpos]
    linarith
  -- the slopes `D'(u_0 + 1) U'(x)`
  let V : Fin K → Fin (localOuterLength N) → ℤ := fun i x =>
    ((k : ℤ) + 1) * A * (((m₁ + i.val : ℕ) : ℤ) + (x.val : ℤ)) ^ k
  let slopes : LocalSlopes shape (K * ℓ ^ r) N := fun index x _ =>
    (Dp : ℝ) * (((finProdFinEquiv.symm index).2.val + 1 : ℕ) : ℝ) *
      (V (finProdFinEquiv.symm index).1 x : ℝ)
  have hslopes : ∀ (i : Fin K) (u : Fin (ℓ ^ r)) x label,
      slopes (finProdFinEquiv (i, u)) x label =
        ((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) * (V i x : ℝ) := by
    intro i u x label
    simp only [slopes, Equiv.symm_apply_apply, Dp]
  have hev : ∀ (index : Fin (K * ℓ ^ r)) label (w : ℝ),
      ((data.datum index).polynomial label).eval w =
        (A : ℝ) * (((m₁ + (finProdFinEquiv.symm index).1.val : ℕ) : ℝ) + w) ^ (k + 1) := by
    intro index label w
    simp only [data, datumOf, polynomialLocalDatum_eval, Ptil, eval_mul, eval_C, eval_pow,
      eval_X, one_mul, add_zero, hk]
  -- test (ii) with zero residual
  have haffine : DilTwoExactAffineForm grid data slopes := by
    intro index _ x
    refine ⟨fun _ _ => rfl, ?_⟩
    intro z _ hzx label t _
    have hzx' : ((ℓ ^ r : ℕ) : ℤ) ∣ z - (x.val : ℤ) := (Int.ModEq.dvd hzx.symm)
    have hDd : (Dp : ℤ) ∣ ((Dp * ((finProdFinEquiv.symm index).2.val + 1) : ℕ) : ℤ) := by
      push_cast; exact Dvd.intro _ rfl
    have hMD : (grid.commonModulus : ℤ) ∣ (Dp : ℤ) ^ 2 := by exact_mod_cast hMD2
    have hDR : (Dp : ℤ) * ((ℓ ^ r : ℕ) : ℤ) = grid.commonModulus := by
      exact_mod_cast hMDR.symm
    obtain ⟨m, hm⟩ := dil_pure_expansion A k
      (((m₁ + (finProdFinEquiv.symm index).1.val : ℕ) : ℤ)) z (x.val : ℤ)
      ((Dp * ((finProdFinEquiv.symm index).2.val + 1) : ℕ) : ℤ) t hzx' hDd hMD hDR
    refine ⟨m, ?_⟩
    have hstepEq : ((data.datum index).step : ℝ) =
        ((Dp * ((finProdFinEquiv.symm index).2.val + 1) : ℕ) : ℝ) := rfl
    rw [hev, hev, hstepEq]
    have hm' := congrArg (fun w : ℤ => (w : ℝ)) hm
    simp only [slopes, V]
    push_cast at hm' ⊢
    linear_combination hm'
  -- test (iii): the excluded outer samples `ℓ_0^{j} ∣ n + x`
  let j₂ : ℕ := primeScaleHeight ℓ N (ρ / (4 * (P.natDegree : ℝ)))
  have hjb : N ^ (ρ / (4 * (P.natDegree : ℝ))) / ℓ ≤ ((ℓ ^ j₂ : ℕ) : ℝ) ∧
      ((ℓ ^ j₂ : ℕ) : ℝ) ≤ N ^ (ρ / (4 * (P.natDegree : ℝ))) :=
    primeScale_bounds hℓ.two_le hN1 (by positivity)
  have hjpos : 0 < ℓ ^ j₂ := pow_pos hℓ.pos j₂
  have hZ1 : 1 ≤ localOuterLength N := by
    have h := dil_outer_length_ge hN2
    have h4 : (2 : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by norm_num) hN2 2
    have h' : (1 : ℝ) ≤ (localOuterLength N : ℝ) := by linarith
    exact_mod_cast h'
  let exc : Fin K → Fin (localOuterLength N) → Prop := fun i x =>
    ℓ ^ j₂ ∣ (m₁ + i.val) + x.val
  let E : ℝ := ((localOuterLength N / ℓ ^ j₂ : ℕ) : ℝ) + 1
  let BV : ℝ := Dc * ((ℓ ^ j₂ : ℕ) : ℝ) ^ k
  have hBV0 : 0 ≤ BV := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hlabel : ∀ label : LocalLabel shape, label.2.1 = fixed.reference.2.1 →
      label = fixed.reference := by
    intro label hlab
    rcases label with ⟨lg, la, lj⟩
    dsimp only at hlab
    have h1 : lj.val = 0 := Nat.lt_one_iff.mp lj.isLt
    have h2 : fixed.reference.2.2.val = 0 := Nat.lt_one_iff.mp fixed.reference.2.2.isLt
    refine Prod.ext (Fin.ext ?_) (Sigma.ext hlab ?_)
    · have := lg.isLt; have := fixed.reference.1.isLt; have : shape.groups = 1 := rfl
      omega
    · exact (Fin.heq_ext_iff (congrArg shape.positionCount hlab)).mpr (h1.trans h2.symm)
  have hslope : LocalSlopeTests grid data slopes := by
    refine dil_pure_slopeTests fixed grid rfl hlabel hℓq r
      (L * (bottomLCM (polynomialBottomModuli fixed ε N) / polynomialBottomModuli fixed ε N sel))
      (ceilingHeight (localRadix fixed ε N) N α) Hc hwcop hQ2 hQsel hM hRM hc hforeign hsize
      hHmax hXpos hKX data (fun _ => rfl) V slopes hslopes exc E BV hE0 hBV0 ?_ ?_ hZ1 ?_
    · intro i
      have h2 := dil_shift_dvd_count (localOuterLength N) (ℓ ^ j₂) (m₁ + i.val)
      calc _ ≤ (((Finset.range (localOuterLength N)).filter
              (fun x : ℕ => ℓ ^ j₂ ∣ (m₁ + i.val) + x)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_)
              Fin.val_injective.injOn)
        _ ≤ E := by simp only [E]; exact_mod_cast h2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨x.isLt, hx⟩
    · intro i x hx
      have hy : (((m₁ + i.val : ℕ) : ℤ) + (x.val : ℤ)) ≠ 0 := by
        have : (0 : ℤ) < ((m₁ + i.val : ℕ) : ℤ) + (x.val : ℤ) := by
          have : 1 ≤ m₁ + i.val := by omega
          omega
        exact this.ne'
      have hj : ¬ ((ℓ ^ j₂ : ℕ) : ℤ) ∣ (((m₁ + i.val : ℕ) : ℤ) + (x.val : ℤ)) := by
        intro hd
        apply hx
        have hd' : ((ℓ ^ j₂ : ℕ) : ℤ) ∣ (((m₁ + i.val + x.val : ℕ)) : ℤ) := by
          push_cast at hd ⊢; exact hd
        exact Int.natCast_dvd_natCast.mp hd'
      have ha : (0 : ℤ) < ((k : ℤ) + 1) * A := by positivity
      obtain ⟨hne, hval⟩ := dil_slope_valuation_le ha hy j₂ k hj
      refine ⟨hne, hval.trans_eq ?_⟩
      simp only [BV, Dc]
      push_cast
      ring
    · -- the numerics
      have hNs : (1 : ℝ) ≤ (P.natDegree : ℝ) := by linarith
      have hE : E / (localOuterLength N : ℝ) ≤
          ℓ * N ^ (-(ρ / (4 * (P.natDegree : ℝ)))) + 1 / (localOuterLength N : ℝ) :=
        dil_exceptional_fraction_le (by omega) hjpos hℓR hN0 hjb.1
      have hBV : BV ≤ Dc * N ^ (ρ / 4) := by
        have h := dil_pow_sub_one_le (s := P.natDegree) (by omega) (Nat.cast_nonneg _) hN1
          hρ.le hjb.2
        rw [show P.natDegree - 1 = k by omega] at h
        exact mul_le_mul_of_nonneg_left h hDc
      have hBc0 : (0 : ℝ) ≤ 2 * (localRadix fixed ε N : ℝ) ^ (40 + 8 * qs) *
          (localRadix fixed ε N : ℝ) ^ ceilingHeight (localRadix fixed ε N) N α := by positivity
      have hBc : 2 * (localRadix fixed ε N : ℝ) ^ (40 + 8 * qs) *
          (localRadix fixed ε N : ℝ) ^ ceilingHeight (localRadix fixed ε N) N α ≤
          2 * (localRadix fixed ε N : ℝ) ^ (41 + 8 * qs) * N ^ α := by
        have h := dil_ceilingHeight_pow_le hQ2 hN1 hα0.le (α := α)
        calc 2 * (localRadix fixed ε N : ℝ) ^ (40 + 8 * qs) *
              (localRadix fixed ε N : ℝ) ^ ceilingHeight (localRadix fixed ε N) N α ≤
            2 * (localRadix fixed ε N : ℝ) ^ (40 + 8 * qs) *
              ((localRadix fixed ε N : ℝ) * N ^ α) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * (localRadix fixed ε N : ℝ) ^ (41 + 8 * qs) * N ^ α := by ring
      have hS := dil_test_count_le hQ1R (Nat.cast_nonneg (Fintype.card (LocalLabel shape)))
        (Nat.cast_nonneg Hc)
      have hmain := dil_pure_numeric_at (q := qs) hρ hαρ (by omega : 1 ≤ P.natDegree) hεs hεq hε1
        hC₁ hDc hℓR hN16 h1 h3 h4 hQlo hQhi hQ0R (dil_outer_length_ge hN2) hE hS hBV0 hBV hBc0 hBc
        hRb.1
      change _ ≤ 1 / (localRadix fixed ε N : ℝ)
      exact hmain
  have htests : DilTwoHypotheses grid data := by
    refine ⟨fun _ _ => rfl, hmassB, fun index _ => ⟨?_, ?_⟩, ⟨slopes, haffine, hslope⟩,
      singleton_retained_offset_tests grid rfl data⟩
    · change ((ℓ ^ r : ℕ) : ℝ) ≤ Real.rpow N (19 / 25 : ℝ)
      exact hRsize
    · refine hroot (data.datum index) (A : ℝ) (fun g => ?_) rfl le_rfl hAN
      simp only [data, datumOf, polynomialLocalDatum, Ptil, leadingCoeff_C_mul_X_pow, one_pow,
        mul_one]
  -- the configuration
  let configuration : DilTwoConfiguration (labels.model.template ε hε cubeCap copyCap) X τ :=
    { scale := N
      scale_ge_two := hN2
      scale_lower := le_rfl
      grid := grid
      count := K * ℓ ^ r
      data := data
      tests := htests
      shiftC := fun _ => dilPowerShift labels P b
      shiftD := fun _ => dilPowerShift labels P b }
  -- sizes of the samples
  let Z := localOuterLength N
  let T := localInnerLength fixed ε N
  have hT1 : 1 ≤ T := by
    have hQpos : 0 < localRadix fixed ε N := by omega
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hQpos.ne')
  have hZ_ub : (Z : ℝ) ≤ N ^ (2 : ℝ) := by
    dsimp [Z, localOuterLength]
    have : 0 ≤ Int.floor (N ^ 2) := Int.floor_nonneg.mpr (by positivity)
    have h1 : ((Int.floor (N ^ 2)).toNat : ℝ) = (Int.floor (N ^ 2) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg this
    rw [h1]; simpa [Real.rpow_natCast] using Int.floor_le (N ^ 2)
  have hNeps : N ^ ε ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hN1 hε1
  have hT_ub : (T : ℝ) ≤ N := by
    dsimp [T, localInnerLength]; rw [Nat.cast_pow]
    calc (localRadix fixed ε N : ℝ) ^ 300 ≤ (N ^ ε) ^ 300 := pow_le_pow_left₀ hQ0R.le hQhi 300
      _ = N ^ (300 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      _ ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hN1 (show 300 * ε ≤ 1 by linarith)
  have hNX : N ^ (mc + 2) ≤ X ^ (1 / 2 : ℝ) := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have key : ∀ m : ℝ, 0 ≤ m → 1 / (2 * (m + 3)) * (m + 2) ≤ 1 / 2 := by
      intro m hm
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hm]
    rw [hτdef]
    exact key mc hmc
  let point : Fin (K * ℓ ^ r) → Fin Z → Fin T → ℤ := fun index x t =>
    (m₁ : ℤ) + ((finProdFinEquiv.symm index).1.val : ℤ) +
      ((x.val + Dp * ((finProdFinEquiv.symm index).2.val + 1) * t.val : ℕ) : ℤ)
  have hbsel : bottomExponent sel shape.degree ρ α (1 / 10) sel = 1 / 10 + α := by
    unfold bottomExponent
    simp
  refine ⟨{ configuration := configuration
            shiftC_eq := fun _ => rfl
            shiftD_eq := fun _ => rfl
            point := point
            model_eq := ?_
            twist_eq := ?_
            translation := ?_ }, ?_, ?_⟩
  · intro index x t label
    change ((data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((data.datum index).step : ℝ) * (t.val : ℝ)) =
      dilPowerModel P (point index x t)
    refine (hev index label _).trans ?_
    have hstepEq : ((data.datum index).step : ℝ) =
        ((Dp * ((finProdFinEquiv.symm index).2.val + 1) : ℕ) : ℝ) := rfl
    rw [hstepEq]
    simp only [dilPowerModel, ← hAR, hk, point]
    push_cast
    ring
  · intro index x t
    change (data.datum index).twist.eval
        ((x.val : ℝ) + ((data.datum index).step : ℝ) * (t.val : ℝ)) =
      θ * ((point index x t : ℤ) : ℝ)
    have hstepEq : ((data.datum index).step : ℝ) =
        ((Dp * ((finProdFinEquiv.symm index).2.val + 1) : ℕ) : ℝ) := rfl
    rw [hstepEq]
    simp only [data, datumOf, polynomialLocalDatum, signedInputTwist_eval, eval_mul, eval_C,
      eval_X]
    erw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, point]
    push_cast
    ring
  · intro G hG
    have key := dil_translation_avg2_le hRpos (by omega : 0 < Z) (by omega : 0 < T) hXpos G hG
      (m₁ : ℤ) K (fun u x t => x.val + Dp * (u.val + 1) * t.val)
      (Z + grid.commonModulus * T) (fun u x t => by
        have hDu : Dp * (u.val + 1) ≤ grid.commonModulus :=
          calc Dp * (u.val + 1) ≤ Dp * ℓ ^ r := Nat.mul_le_mul_left _ u.isLt
            _ = grid.commonModulus := hMDR.symm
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
            G ((m₁ : ℤ) + (i : ℤ) + ((x.val + Dp * (u.val + 1) * t.val : ℕ) : ℤ))) /
            ((Z : ℂ) * (T : ℂ))) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [point, Equiv.symm_apply_apply]
      exact Fin.sum_univ_eq_sum_range (fun i => ∑ u : Fin (ℓ ^ r),
        (((X * ((ℓ ^ r : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((∑ x : Fin Z, ∑ t : Fin T,
            G ((m₁ : ℤ) + (i : ℤ) + ((x.val + Dp * (u.val + 1) * t.val : ℕ) : ℤ))) /
            ((Z : ℂ) * (T : ℂ)))) K
    change ‖(X : ℂ)⁻¹ * (∑ n ∈ Finset.Icc m₁ m₂, G (n : ℤ)) -
      ∑ index : Fin (K * ℓ ^ r), (data.mass index : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (point index x t)) / ((Z : ℂ) * (T : ℂ)))‖ ≤
      4 * X ^ (-(1 / 2 : ℝ))
    rw [hsrc, hfin]
    exact key.trans (dil_pure_translation_cost hmc hN1 hXpos hZ_ub hT_ub hMsize hNX)
  · -- the selected height lies in the window range
    change grid.retainedHeight ≤ localUpperHeight fixed ε N sel
    refine grid.retainedHeight_le.trans (le_of_lt ?_)
    have hup := dil_window_le_upper (epsilon := ε) fixed hN1 sel (by rw [hQsel]; exact hQ2)
    rw [hQsel] at hup
    have hlowQ : (localRadix fixed ε N : ℝ) ^ grid.lowerHeight sel ≤
        (localRadix fixed ε N : ℝ) * N ^ (1 / 10 + α) := by
      rw [hlowsel]; exact dil_ceilingHeight_pow_le hQ2 hN1 (by linarith)
    have hwin : 1 / 10 + α + 1 < fixed.windowLength := by
      have h := hlength sel
      rw [hbsel] at h
      exact h
    have hNw : (localRadix fixed ε N : ℝ) * N ^ (1 / 10 + α) < N ^ fixed.windowLength := by
      have h1' : (localRadix fixed ε N : ℝ) * N ^ (1 / 10 + α) ≤ N * N ^ (1 / 10 + α) :=
        mul_le_mul_of_nonneg_right (hQhi.trans hNeps) (by positivity)
      have h2' : N * N ^ (1 / 10 + α) = N ^ (1 + (1 / 10 + α)) := by
        rw [Real.rpow_add hN0 1 (1 / 10 + α), Real.rpow_one]
      have h3' : N ^ (1 + (1 / 10 + α)) < N ^ fixed.windowLength :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      linarith
    have hlt' : (localRadix fixed ε N : ℝ) ^ grid.lowerHeight sel <
        (localRadix fixed ε N : ℝ) ^ localUpperHeight fixed ε N sel := by linarith
    have hQ1' : (1 : ℝ) < localRadix fixed ε N := by exact_mod_cast (show 1 < _ by omega)
    exact (pow_lt_pow_iff_right₀ hQ1').mp hlt'
  · -- the full ranges dominate the readouts
    have hXN : X ^ (B₀ + (P.natDegree : ℝ) + 1) ≤ N ^ fixed.windowLength := by
      rw [hNdef, ← Real.rpow_mul hXpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      change B₀ + (P.natDegree : ℝ) + 1 ≤ τ * windowLen
      have h : τ * ((B₀ + (P.natDegree : ℝ) + 2) / τ) = B₀ + (P.natDegree : ℝ) + 2 := by
        field_simp
      rw [hwindef, mul_add, h]
      linarith
    have hgen : ∀ m : ℕ, m ≤ p → ∀ (label : LocalLabel shape), ∀ n ∈ Finset.Icc m₁ m₂,
        ((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n + dilPowerShift labels P b label <
          (localBaseRadix fixed ε N label.2.1 : ℝ) ^ localUpperHeight fixed ε N label.2.1 := by
      intro m hm label n hn
      have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hm₂
      have hu : ((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n ≤
          (((p ^ P.natDegree : ℕ) : ℝ) * (A : ℝ)) * X ^ P.natDegree := by
        unfold dilPowerModel
        rw [← hAR]
        have hmp : ((m ^ P.natDegree : ℕ) : ℝ) ≤ ((p ^ P.natDegree : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left hm _
        have hn0 : (0 : ℝ) ≤ (((n : ℤ)) : ℝ) := by positivity
        have hnp : (((n : ℤ)) : ℝ) ^ P.natDegree ≤ X ^ P.natDegree :=
          pow_le_pow_left₀ hn0 (by push_cast; exact hnX) _
        calc ((m ^ P.natDegree : ℕ) : ℝ) * ((A : ℝ) * (((n : ℤ)) : ℝ) ^ P.natDegree) ≤
            ((p ^ P.natDegree : ℕ) : ℝ) * ((A : ℝ) * X ^ P.natDegree) :=
              mul_le_mul hmp (mul_le_mul_of_nonneg_left hnp hAR0.le) (by positivity)
                (by positivity)
          _ = _ := by ring
      have h := dil_pow_bound hX1 hB₀ (by positivity) hu (hb (labels.mach label.2.1)) hXlin
      have hup := dil_window_le_upper (epsilon := ε) fixed hN1 label.2.1
        (by have := (hQa label.2.1).2.2; omega)
      exact h.trans_le (hXN.trans hup)
    intro label n hn
    exact ⟨hgen p le_rfl label n hn, hgen p' hlt.le label n hn⟩

end GelfondSarnak.AutomaticOrbits
