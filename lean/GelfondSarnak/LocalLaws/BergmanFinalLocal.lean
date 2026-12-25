import GelfondSarnak.LocalLaws.BergmanFinalSmall
import GelfondSarnak.LocalLaws.ToolsLattice
import GelfondSarnak.LocalLaws.BergmanAssembly

/-!
# Completion of `cllt:bg`, parts (iii) and (iv)

Paper, `pisot-laws.tex`, proof "Completion of Theorem `cllt:bg`": "For the local law use
Lemma `a:lattice-inversion` with dimension and lattice one, `m = μ_*L`, `Σ = v_*L`,
`w = ⌈(log L)^7⌉`, `δ = 0`, `M = 5`. Its two analytic hypotheses are the central and full-torus
bounds just displayed, and `v_* > 0` follows from the exact finite model in Section
`cllt:bgmodel`. The error is `O(wT₀² + L^{−5}) = O((log L)⁸/L)`, uniformly in the target `j`;
its main term is the stated density. Finally at `X = φ^{j/(sμ_*)}` the main term for primes is a
positive constant times `L^{−1/2}`, larger than the error for large `j`."

* `bergmanLocalLaw_of_compare : BergmanCompareStatement → BergmanLocalLawStatement` (Lemma
  `a:lattice-inversion` is `latticeInversion_holds`; the lattice width `w + 1` is used
  in place of `w`);
* `bergmanPrimeValues_of_localLaw : BergmanLocalLawStatement → BergmanPrimeValuesStatement`;
* `bergmanTheorem_of_compare : BergmanCompareStatement → BergmanTheoremStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Real MeasureTheory Filter Matrix

/-! ## The one-dimensional lattice data -/

/-- The integer vector `S_φ(P(n))` of dimension one. -/
def bgSvec (P : Polynomial ℚ) : ℕ → Fin 1 → ℤ := fun n _ => bgScore P n

/-- The lattice `ℤ` (`D = 1`). -/
def bgDm : Fin 1 → ℕ := fun _ => 1

/-- `Σ = v_*L`. -/
def bgSig (L : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => bgVar * L

theorem bg_residue_univ (S : ℕ → Fin 1 → ℤ) (r : Fin 1 → ℤ) :
    latResidueSet S bgDm r = Set.univ := by
  ext n
  simp [latResidueSet, bgDm, Int.ModEq]

theorem bg_latFourier (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (r : Fin 1 → ℤ)
    (t : Fin 1 → ℝ) :
    latFourier (bgSmp primes X) (bgSvec P) bgDm r t =
      bgExpSum P primes X (t 0) / (bgSampleSize primes X : ℂ) := by
  unfold latFourier
  rw [bg_residue_univ, Measure.restrict_univ, bg_smp_integral_C]
  unfold bgExpSum
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fin.sum_univ_one, eR_eq_e]
  rfl

theorem bg_latMass (P : Polynomial ℚ) (primes : Bool) {X : ℝ} (hX : 2 ≤ X) (r : Fin 1 → ℤ) :
    latMass (bgSmp primes X) (bgSvec P) bgDm r = 1 := by
  have hP := bg_smp_prob primes hX
  unfold latMass
  rw [bg_residue_univ, measure_univ, ENNReal.toReal_one]

theorem bg_norm_fin1 (t : Fin 1 → ℝ) : ‖t‖ = |t 0| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  · have := norm_le_pi_norm t 0
    rwa [Real.norm_eq_abs] at this

theorem bg_quad (L : ℝ) (x : Fin 1 → ℝ) : x ⬝ᵥ (bgSig L *ᵥ x) = bgVar * L * x 0 ^ 2 := by
  simp only [bgSig, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one]
  ring

theorem bg_sig_symm (L : ℝ) : (bgSig L).transpose = bgSig L := Matrix.diagonal_transpose _

theorem bg_sig_bounds (L : ℝ) (x : Fin 1 → ℝ) :
    bgVar * L * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (bgSig L *ᵥ x) ∧
      x ⬝ᵥ (bgSig L *ᵥ x) ≤ bgVar * L * (∑ i, x i ^ 2) := by
  rw [bg_quad, Fin.sum_univ_one]
  exact ⟨le_rfl, le_rfl⟩

theorem bg_gaussMain {L : ℝ} (hL : 0 < L) (j : ℤ) :
    latGaussMain bgDm 1 (fun _ => bgMu * L) (bgSig L) (fun _ => j) = bgGauss L j := by
  have hv := bergmanConstants_holds.2
  have hvL : 0 < bgVar * L := mul_pos hv hL
  have hdet : (bgSig L).det = bgVar * L := by
    simp [bgSig]
  have hinv : (bgSig L)⁻¹ = Matrix.diagonal fun _ => (bgVar * L)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [bgSig, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ hvL.ne']
    exact Matrix.diagonal_one
  unfold latGaussMain bgGauss
  rw [hdet, hinv]
  simp only [bgDm, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one, Nat.cast_one, mul_one]
  have hsq : Real.sqrt (2 * Real.pi * bgVar * L) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (bgVar * L) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hrpow : (2 * Real.pi) ^ ((1 : ℝ) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow]
  rw [hsq, hrpow]
  have hexp : -(1 / 2) * (((j : ℝ) - bgMu * L) * ((bgVar * L)⁻¹ * ((j : ℝ) - bgMu * L))) =
      -((j : ℝ) - bgMu * L) ^ 2 / (2 * bgVar * L) := by
    field_simp
  rw [hexp]
  field_simp

theorem bg_level_set (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (j : ℤ) :
    ((bgSmp primes X) (bgSvec P ⁻¹' {fun _ => j})).toReal =
      bgValueCount P primes X j / bgSampleSize primes X := by
  have hset : bgSvec P ⁻¹' {fun _ => j} = {n | bgScore P n = j} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; exact h
  rw [hset, ← measureReal_def, ← integral_indicator_one (MeasurableSet.of_discrete),
    bg_smp_integral_R]
  unfold bgValueCount
  congr 1
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]

/-! ## Part (iii) -/

/-- Paper: `cllt:bg` (iii), from Lemma `cllt:bgcompare` and Lemma `a:lattice-inversion`. -/
theorem bergmanLocalLaw_of_compare (hC : BergmanCompareStatement) : BergmanLocalLawStatement := by
  intro P hPint hP1 hlead
  obtain ⟨c', AL, hc', hAL, hlarge⟩ := bg_large_norm hPint hP1 hlead
  obtain ⟨hμ, hv⟩ := bergmanConstants_holds
  set κ := min c' (2 * π ^ 2 * bgVar) with hκdef
  have hκ : 0 < κ := lt_min hc' (by positivity)
  obtain ⟨hA₀1, hA₀κ⟩ := bg_A0_choice hκ
  set A₀ := Real.sqrt (12 / κ) + 1 with hA₀def
  obtain ⟨Ac, Xc, hXc2, hcf⟩ := bg_cf_central hC hPint hP1 hlead (K := A₀) (by positivity)
  set Alat := |Ac| + AL + 1 with hAlat
  have hAlat0 : 0 < Alat := by positivity
  obtain ⟨K₀, hK₀⟩ := latticeInversion_holds 1 le_rfl bgDm (fun _ => le_rfl) bgVar bgVar Alat 7
    c' 5 hv hv hAlat0 (by norm_num) hc' (by norm_num)
  set K := max K₀ A₀ with hKdef
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hKA : A₀ ≤ K := le_max_right _ _
  obtain ⟨Cerr, hCerr⟩ := hK₀ K (le_max_left _ _)
  have hev : ∀ᶠ L in atTop, 3 ≤ L ∧ 1 ≤ Real.log L ∧ 4 * K ^ 2 * Real.log L ^ 1 ≤ L :=
    (eventually_ge_atTop 3).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      (bg_logpow_le 1 _))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  obtain ⟨X₂, hX₂2, hX₂⟩ := bg_L_large P hP1 L₁
  refine ⟨|Cerr| * (3 * K ^ 2 + 1), max (max Xc X₂) 3, fun X hX primes j => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX2 : 2 ≤ X := by linarith
  have hXc : Xc ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  obtain ⟨hL3, hlog1, hLK⟩ := hL₁ (bgL P X)
    (hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX))
  rw [pow_one] at hLK
  have hP := bg_smp_prob primes hX2
  have hcfX := hcf X hXc primes
  have hlargeX := hlarge X hX3 primes
  have hlev := bg_level_set P primes X j
  have hFour := bg_latFourier P primes X
  have hmass := bg_latMass P primes hX2
  generalize hLdef : bgL P X = L at hL3 hlog1 hLK hcfX hlargeX ⊢
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ Real.log L / L := div_nonneg (by linarith) hL0.le
  have hw0 : (0 : ℝ) ≤ bgW L := Nat.cast_nonneg _
  have hKhalf : K * Real.sqrt (Real.log L / L) ≤ 1 / 2 := by
    have h1 : (K * Real.sqrt (Real.log L / L)) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq]
      rw [show K ^ 2 * (Real.log L / L) = (K ^ 2 * Real.log L) / L by ring, div_le_iff₀ hL0]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h1
  -- the off-centre hypothesis
  have hoff : ∀ r : Fin 1 → ℤ, ∀ t ∈ latFundamental bgDm,
      ‖latFourier (bgSmp primes X) (bgSvec P) bgDm r t‖ ≤
        Alat * L ^ (7 : ℝ) * Real.exp (-c' * L * ‖t‖ ^ 2) := by
    intro r t ht
    rw [hFour, bg_norm_fin1]
    have ht0 : |t 0| ≤ 1 / 2 := by
      have := ht 0
      simpa [bgDm] using this
    have hd : |t 0| ≤ distZ (t 0) := bg_abs_le_distZ ht0
    refine (hlargeX (t 0)).trans ?_
    rw [show (L ^ (7 : ℝ)) = L ^ (7 : ℕ) by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    have hexp : Real.exp (-(c' * L * distZ (t 0) ^ 2)) ≤ Real.exp (-c' * L * |t 0| ^ 2) := by
      apply Real.exp_le_exp.2
      have : |t 0| ^ 2 ≤ distZ (t 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      have : c' * L * |t 0| ^ 2 ≤ c' * L * distZ (t 0) ^ 2 := by gcongr
      linarith
    have hAA : AL ≤ Alat := by rw [hAlat]; linarith [abs_nonneg Ac]
    calc AL * L ^ 7 * Real.exp (-(c' * L * distZ (t 0) ^ 2)) ≤
        Alat * L ^ 7 * Real.exp (-c' * L * |t 0| ^ 2) := by gcongr
      _ = _ := rfl
  -- the central hypothesis
  have hcen : ∀ r : Fin 1 → ℤ, ∀ t : Fin 1 → ℝ, ‖t‖ ≤ K * Real.sqrt (Real.log L / L) →
      ‖latFourier (bgSmp primes X) (bgSvec P) bgDm r t -
          (latMass (bgSmp primes X) (bgSvec P) bgDm r : ℂ) *
            e (∑ i, t i * (fun _ => bgMu * L) i) *
            (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (bgSig L *ᵥ t)))) : ℂ)‖ ≤
        Alat * (((bgW L : ℝ) + 1) * ‖t‖ + 0) := by
    intro r t ht
    rw [bg_norm_fin1] at ht
    rw [hFour, hmass, bg_norm_fin1, bg_quad]
    have he : (((1 : ℝ) : ℂ)) * e (∑ i, t i * (fun _ => bgMu * L) i) = eR (t 0 * bgMu * L) := by
      rw [Fin.sum_univ_one, ← eR_eq_e, Complex.ofReal_one, one_mul]
      congr 1; ring
    have hg : Real.exp (-(2 * Real.pi ^ 2 * (bgVar * L * t 0 ^ 2))) =
        Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * t 0 ^ 2)) := by congr 1; ring
    rw [he, hg, add_zero]
    have hθ0 : 0 ≤ |t 0| := abs_nonneg _
    by_cases hs : |t 0| ≤ A₀ * Real.sqrt (Real.log L / L)
    · refine (hcfX (t 0) hs).trans ?_
      have : Ac ≤ Alat := by rw [hAlat]; linarith [le_abs_self Ac]
      calc Ac * |t 0| * ((bgW L : ℝ) + 1) ≤ Alat * |t 0| * ((bgW L : ℝ) + 1) := by gcongr
        _ = Alat * (((bgW L : ℝ) + 1) * |t 0|) := by ring
    · push Not at hs
      have hhalf : |t 0| ≤ 1 / 2 := ht.trans hKhalf
      have h := bg_far_bound hAL (min_le_left _ _) (min_le_right _ _) hκ hA₀1 hA₀κ hL1 hlog1
        hhalf hs (hlargeX (t 0))
      refine h.trans ?_
      have : AL + 1 ≤ Alat := by rw [hAlat]; linarith [abs_nonneg Ac]
      calc (AL + 1) * |t 0| ≤ Alat * |t 0| := by gcongr
        _ ≤ Alat * (((bgW L : ℝ) + 1) * |t 0|) := by
            gcongr
            nlinarith
  have hres := hCerr L hL3 ℕ (bgSmp primes X) (le_of_eq measure_univ) (bgSvec P)
    (measurable_of_countable _) (fun _ => bgMu * L) (bgSig L) (bg_sig_symm L) (bg_sig_bounds L)
    ((bgW L : ℝ) + 1) 0 (by positivity) le_rfl hoff hcen (fun _ => j)
  rw [hlev, hmass, bg_gaussMain hL0] at hres
  refine hres.trans ?_
  -- the error `O(wT² + L^{−5})`
  have hsq : (K * Real.sqrt (Real.log L / L)) ^ (1 + 1) = K ^ 2 * (Real.log L / L) := by
    rw [mul_pow, Real.sq_sqrt hq]
  rw [hsq, zero_mul, add_zero]
  have hw : (bgW L : ℝ) + 1 ≤ 3 * Real.log L ^ 7 := by
    have h1 : (bgW L : ℝ) ≤ Real.log L ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ Real.log L ^ 7 := one_le_pow₀ hlog1
    linarith
  have hL5 : L ^ (-(5 : ℝ)) ≤ Real.log L ^ 8 / L := by
    have h1 : L ^ (-(5 : ℝ)) ≤ L ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : 1 ≤ Real.log L ^ 8 := one_le_pow₀ hlog1
    calc L ^ (-(5 : ℝ)) ≤ L⁻¹ := h1
      _ = 1 / L := inv_eq_one_div L
      _ ≤ Real.log L ^ 8 / L := div_le_div_of_nonneg_right h2 hL0.le
  have hmain : ((bgW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) ≤ 3 * K ^ 2 * (Real.log L ^ 8 / L) := by
    have h0 : 0 ≤ K ^ 2 * (Real.log L / L) := by positivity
    calc ((bgW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) ≤
        3 * Real.log L ^ 7 * (K ^ 2 * (Real.log L / L)) := mul_le_mul_of_nonneg_right hw h0
      _ = 3 * K ^ 2 * (Real.log L ^ 8 / L) := by ring
  have hsum0 : 0 ≤ ((bgW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) + L ^ (-(5 : ℝ)) := by
    positivity
  calc Cerr * (((bgW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) + L ^ (-(5 : ℝ)))
      ≤ |Cerr| * (((bgW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) + L ^ (-(5 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hsum0
    _ ≤ |Cerr| * (3 * K ^ 2 * (Real.log L ^ 8 / L) + Real.log L ^ 8 / L) := by
        gcongr
    _ = |Cerr| * (3 * K ^ 2 + 1) * Real.log L ^ 8 / L := by ring

/-! ## Part (iv) -/

/-- Paper: `cllt:bg` (iv), from part (iii): "at `X = φ^{j/(sμ_*)}` the main term for primes is
a positive constant times `L^{−1/2}`, larger than the error for large `j`." -/
theorem bergmanPrimeValues_of_localLaw (hLL : BergmanLocalLawStatement) :
    BergmanPrimeValuesStatement := by
  intro P hPint hP1 hlead
  obtain ⟨C, X₀, hLLP⟩ := hLL P hPint hP1 hlead
  obtain ⟨hμ, hv⟩ := bergmanConstants_holds
  set s : ℝ := (P.natDegree : ℝ) with hs
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; exact_mod_cast hP1
  have hφ := one_lt_goldenRatio
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hev : ∀ᶠ L in atTop, 3 ≤ L ∧ (4 * Real.pi * bgVar * C ^ 2 + 1) * Real.log L ^ 16 ≤ L :=
    (eventually_ge_atTop 3).and (bg_logpow_le 16 _)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  set Lmin := max L₁ (s * Real.logb goldenRatio (max X₀ 2)) with hLmin
  refine ⟨⌈bgMu * Lmin⌉ + 1, fun j hj => ?_⟩
  set L : ℝ := (j : ℝ) / bgMu with hLdef
  have hj' : bgMu * Lmin < j := by
    have h1 : bgMu * Lmin ≤ (⌈bgMu * Lmin⌉ : ℝ) := Int.le_ceil _
    have h2 : ((⌈bgMu * Lmin⌉ + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at h2
    linarith
  have hLL' : Lmin ≤ L := by
    rw [hLdef, le_div_iff₀ hμ]; linarith
  obtain ⟨hL3, hLlog⟩ := hL₁ L (le_trans (le_max_left _ _) hLL')
  set X : ℝ := goldenRatio ^ (L / s) with hXdef
  have hX0 : 0 < X := Real.rpow_pos_of_pos hφ0 _
  have hLX : bgL P X = L := by
    rw [bgL, hXdef, Real.logb_rpow hφ0 hφ.ne', ← hs]
    field_simp
  have hXge : max X₀ 2 ≤ X := by
    have h1 : s * Real.logb goldenRatio (max X₀ 2) ≤ L := le_trans (le_max_right _ _) hLL'
    have h2 : Real.logb goldenRatio (max X₀ 2) ≤ L / s := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact (Real.logb_le_iff_le_rpow hφ (by positivity)).1 h2
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hXge
  have h := hLLP X (le_trans (le_max_left _ _) hXge) true j
  rw [hLX] at h
  have hL0 : 0 < L := by linarith
  have hgauss : bgGauss L j = 1 / Real.sqrt (2 * Real.pi * bgVar * L) := by
    unfold bgGauss
    have : (j : ℝ) - bgMu * L = 0 := by rw [hLdef]; field_simp; ring
    rw [this]
    simp
  rw [hgauss] at h
  have hq : 0 < 2 * Real.pi * bgVar * L := by positivity
  have hsq : 0 < Real.sqrt (2 * Real.pi * bgVar * L) := Real.sqrt_pos.2 hq
  have hlog0 : 0 < Real.log L := Real.log_pos (by linarith)
  -- the error is smaller than the main term
  set u := |C| * Real.log L ^ 8 with hu
  have hu0 : 0 ≤ u := by positivity
  have hkey : u * Real.sqrt (2 * Real.pi * bgVar * L) < L := by
    have h1 : (u * Real.sqrt (2 * Real.pi * bgVar * L)) ^ 2 < L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq.le, hu, mul_pow, sq_abs, ← pow_mul]
      have hl16 : 0 < Real.log L ^ 16 := by positivity
      have h2 : 2 * Real.pi * bgVar * C ^ 2 * Real.log L ^ 16 <
          (4 * Real.pi * bgVar * C ^ 2 + 1) * Real.log L ^ 16 := by
        have : 0 ≤ 2 * Real.pi * bgVar * C ^ 2 * Real.log L ^ 16 := by positivity
        nlinarith
      have h3 : 2 * Real.pi * bgVar * C ^ 2 * Real.log L ^ 16 < L := lt_of_lt_of_le h2 hLlog
      have e : C ^ 2 * Real.log L ^ (8 * 2) * (2 * Real.pi * bgVar * L) =
          (2 * Real.pi * bgVar * C ^ 2 * Real.log L ^ 16) * L := by ring
      rw [e, show L ^ 2 = L * L by ring]
      exact mul_lt_mul_of_pos_right h3 hL0
    exact lt_of_pow_lt_pow_left₀ 2 hL0.le h1
  have herr : C * Real.log L ^ 8 / L < 1 / Real.sqrt (2 * Real.pi * bgVar * L) := by
    have h1 : C * Real.log L ^ 8 / L ≤ u / L := by
      apply div_le_div_of_nonneg_right _ hL0.le
      rw [hu]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : u / L < 1 / Real.sqrt (2 * Real.pi * bgVar * L) := by
      rw [div_lt_div_iff₀ hL0 hsq, one_mul]; exact hkey
    linarith
  have hpos : 0 < bgValueCount P true X j / bgSampleSize true X := by
    have := (abs_le.1 h).1
    linarith
  have hB : 0 < bgSampleSize true X := by
    unfold bgSampleSize; exact_mod_cast bg_sample_pos true hX2
  have hcount : 0 < bgValueCount P true X j := by
    by_contra hc
    push Not at hc
    have : bgValueCount P true X j / bgSampleSize true X ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hB.le
    linarith
  unfold bgValueCount at hcount
  have hne : ((bgSample true X).filter fun n => bgScore P n = j).Nonempty := by
    apply Finset.card_pos.1
    exact_mod_cast hcount
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_filter] at hp
  refine ⟨p, ?_, hp.2⟩
  have := hp.1
  unfold bgSample at this
  simp only [ite_true] at this
  exact (Finset.mem_filter.1 this).2

/-! ## Theorem `cllt:bg` -/

/-- Paper: Theorem `cllt:bg`, all parts, from Lemma `cllt:bgcompare`. -/
theorem bergmanTheorem_of_compare (hC : BergmanCompareStatement) : BergmanTheoremStatement :=
  bergmanTheorem_of_parts (bergmanSmallFreqSharp_of_compare hC) (bergmanLocalLaw_of_compare hC)
    (bergmanPrimeValues_of_localLaw (bergmanLocalLaw_of_compare hC))

end GelfondSarnak.LocalLaws
