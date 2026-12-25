import GelfondSarnak.LocalLaws.RankPlltCentral
import GelfondSarnak.LocalLaws.ToolsLattice
import GelfondSarnak.LocalLaws.ToolsLatticeTorus

/-!
# The common local inversion (`cllt:pllt`, Section "The common local inversion")

Paper, `appendices/pisot-laws.tex`: Lemma `a:lattice-inversion` in dimension one with lattice
`D = |f(1)|`, centre `μ_+L`, variance `σ_+²L`, boundary parameter `w = ⌈t⁹⌉`, `δ = 0`, `M = 10`.
The finite Fourier expansion of `1_{z(v) ≡ k (D)}` turns the central formula of
`pllt_central_core` into the central hypothesis with the exact residue mass; the off-centre
hypothesis comes from a full-torus character bound by the final observation of Section
`a:local-tools` (`latticeTorusOffCentre_holds`).

The result `pllt_inversion_core` has three hypotheses about the score on the sample at a given
`X`: the moment comparison (cllt:pmom) (`PlltMomentHyp`), the score comparison
`|z − Y₁ − μ_+L| ≤ C_Rw`, and the full-torus bound `|E_X e(θz)| ≤ A L⁷ exp(−cL‖Dθ‖²)`. Its error
`O(t¹⁰/L)` is stated in the weaker form `O((log L)¹²/L)` of (cllt:plltformula).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory
open scoped Matrix

/-! ### Residue selection on the sample -/

theorem plawExpect_finset_sum (ps : Bool) (X : ℝ) {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) :
    plawExpect ps X (fun n => ∑ a ∈ s, f a n) = ∑ a ∈ s, plawExpect ps X (f a) := by
  unfold plawExpect
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem residue_ite_expand {D : ℕ} (hD : 1 ≤ D) (n r : ℤ) :
    (if n ≡ r [ZMOD (D : ℤ)] then (1 : ℂ) else 0) =
      (D : ℂ)⁻¹ * ∑ a ∈ range D, e (-((a : ℝ) * r / D)) * e ((a : ℝ) * n / D) := by
  have h := sum_range_e_div hD (n - r)
  have hiff : n ≡ r [ZMOD (D : ℤ)] ↔ (D : ℤ) ∣ n - r := by
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
  have hsum : ∑ a ∈ range D, e (-((a : ℝ) * r / D)) * e ((a : ℝ) * n / D) =
      ∑ a ∈ range D, e ((a : ℝ) * ((n - r : ℤ) : ℝ) / D) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e_add]; congr 1; push_cast; ring
  rw [hsum, h]
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_cases hd : (D : ℤ) ∣ n - r
  · rw [if_pos (hiff.2 hd), if_pos hd, inv_mul_cancel₀ hD0]
  · rw [if_neg (fun h' => hd (hiff.1 h')), if_neg hd, mul_zero]

/-- `E_X(1_{z ≡ r} g) = D^{−1}∑_{a < D} e(−ar/D) E_X(χ_a g)`. -/
theorem plaw_residue_expand (ps : Bool) (X : ℝ) {D : ℕ} (hD : 1 ≤ D) (z : ℕ → ℤ) (r : ℤ)
    (g : ℕ → ℂ) :
    plawExpect ps X (fun n => if z n ≡ r [ZMOD (D : ℤ)] then g n else 0) =
      (D : ℂ)⁻¹ * ∑ a ∈ range D,
        e (-((a : ℝ) * r / D)) * plawExpect ps X (fun n => plltChi D z a n * g n) := by
  have hpt : ∀ n, (if z n ≡ r [ZMOD (D : ℤ)] then g n else 0) =
      ∑ a ∈ range D, ((D : ℂ)⁻¹ * e (-((a : ℝ) * r / D))) * (plltChi D z a n * g n) := by
    intro n
    have h1 := residue_ite_expand hD (z n) r
    have h2 : (if z n ≡ r [ZMOD (D : ℤ)] then g n else 0) =
        (if z n ≡ r [ZMOD (D : ℤ)] then (1 : ℂ) else 0) * g n := by
      split_ifs <;> simp
    rw [h2, h1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [plltChi]; ring
  simp_rw [hpt]
  rw [plawExpect_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [plawExpect_const_mul]; ring

theorem plawExpect_ite_eq_setIntegral (ps : Bool) (X : ℝ) (E : ℕ → Prop) [DecidablePred E]
    (g : ℕ → ℂ) :
    plawExpect ps X (fun n => if E n then g n else 0) = ∫ n in {n | E n}, g n ∂plawMeasure ps X := by
  rw [plawExpect_eq_integral, ← integral_indicator MeasurableSet.of_discrete]
  congr 1; funext n
  simp [Set.indicator_apply]

/-! ### The Gaussian of the one-dimensional lattice inversion -/

theorem latGaussMain_one (D : ℕ) (ρ μ σsq L : ℝ) (hσL : 0 < σsq * L) (k : ℤ) :
    latGaussMain (fun _ : Fin 1 => D) ρ (fun _ => μ * L)
        (Matrix.diagonal (fun _ : Fin 1 => σsq * L)) (fun _ => k) =
      D * ρ * plawGauss μ σsq L k := by
  have hinv : (Matrix.diagonal (fun _ : Fin 1 => σsq * L))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 => (σsq * L)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ hσL.ne']
    exact Matrix.diagonal_one
  unfold latGaussMain plawGauss
  rw [hinv]
  simp only [Fin.prod_univ_one, Matrix.det_diagonal, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_one, Nat.cast_one]
  rw [← Real.sqrt_eq_rpow,
    show 2 * Real.pi * σsq * L = (2 * Real.pi) * (σsq * L) by ring,
    Real.sqrt_mul (x := 2 * Real.pi) (by positivity) (σsq * L)]
  have hexp : -(1 / 2) * (((k : ℝ) - μ * L) * ((σsq * L)⁻¹ * ((k : ℝ) - μ * L))) =
      -((k : ℝ) - μ * L) ^ 2 / (2 * (σsq * L)) := by
    field_simp
  rw [hexp, show 2 * σsq * L = 2 * (σsq * L) by ring]
  ring

/-! ### The common local inversion -/

/-- Paper, Section "The common local inversion", conditional on (cllt:pmom)
(`PlltMomentHyp`), the score comparison `|z − Y₁ − μ_+L| ≤ C_Rw` on the sample, and the
full-torus character bound `|E_X e(θz)| ≤ A L⁷ exp(−cL‖Dθ‖²_𝕋)` (from `c:pisot-character`,
`c:rank-character`). Then
`|Pr_X(z = k) − D Pr_X(z ≡ k (mod D)) exp(−(k−μ_+L)²/(2σ_+²L))/√(2πσ_+²L)| ≤ C(log L)¹²/L`
for every `k`, with constants chosen before `X` and independent of the sample and the score. -/
theorem pllt_inversion_core {β : ℝ} (hP : IsPisot β) {μ σsq : ℝ} (hc : PlltCapConstants β μ σsq)
    (s D : ℕ) (hs : 1 ≤ s) (hD : 1 ≤ D) (cm Cm CR Aoff coff : ℝ) (hcm : 0 < cm)
    (hAoff : 0 < Aoff) (hcoff : 0 < coff) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (ps : Bool) (z : ℕ → ℤ) (Y1 : ℕ → ℝ),
      PlltMomentHyp β s D μ cm Cm ps X z Y1 →
      (∀ n ∈ Icc 1 ⌊X⌋₊, |(z n : ℝ) - Y1 n - μ * plawL β s X| ≤ CR * innerW β s X) →
      (∀ θ : ℝ, ‖plawExpect ps X (fun n => e (θ * z n))‖ ≤
        Aoff * plawL β s X ^ 7 * Real.exp (-coff * plawL β s X * circleNorm (D * θ) ^ 2)) →
      ∀ k : ℤ, |plawProb ps X (fun n => z n = k) -
          D * plawProb ps X (fun n => z n ≡ k [ZMOD (D : ℤ)]) *
            plawGauss μ σsq (plawL β s X) k| ≤
        C * Real.log (plawL β s X) ^ 12 / plawL β s X := by
  have hσ : 0 < σsq := pllt_sigma_pos hP hc
  obtain ⟨K₀, hK₀⟩ := latticeInversion_holds 1 le_rfl (fun _ => D) (fun _ => hD) σsq σsq Aoff 7
    coff 10 hσ hσ hAoff (by norm_num) hcoff (by norm_num)
  set K : ℝ := max K₀ 1 with hKdef
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cerr, hCerr⟩ := hK₀ K (le_max_left _ _)
  obtain ⟨Ac, X₀, hAc0, hX₀2, hcore⟩ := pllt_central_core hP hc s D hs hD cm Cm CR hcm K hK 3
  refine ⟨max Cerr 0 * (2 * (Ac / Aoff) * K ^ 2 + 1), X₀,
    fun X hX ps z Y1 hmomH hzY hoff k => ?_⟩
  obtain ⟨-, hL3, ht1, hcen⟩ := hcore X hX
  have hX2 : 2 ≤ X := le_trans hX₀2 hX
  haveI : Fact (2 ≤ X) := ⟨hX2⟩
  have hcen' := hcen ps z Y1 hmomH hzY
  set L := plawL β s X with hLdef
  set t := Real.log L with htdef
  have ht1' : 1 ≤ t := ht1
  set w : ℕ := innerW β s X with hwdef
  set ν := plawMeasure ps X with hνdef
  set S : ℕ → Fin 1 → ℤ := fun n _ => z n with hSdef
  set Dm : Fin 1 → ℕ := fun _ => D with hDm
  set m : Fin 1 → ℝ := fun _ => μ * L with hm
  set Sig : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => σsq * L) with hSig
  set w' : ℝ := Ac / Aoff * w with hw'
  have hL0 : 0 < L := by linarith
  have hσL : 0 < σsq * L := mul_pos hσ hL0
  have hw'0 : 0 ≤ w' := by positivity
  have hq : ∀ x : Fin 1 → ℝ, x ⬝ᵥ (Sig *ᵥ x) = σsq * L * ∑ i, x i ^ 2 := by
    intro x
    simp only [hSig, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one]
    ring
  have hset : ∀ r : Fin 1 → ℤ, latResidueSet S Dm r = {n | z n ≡ r 0 [ZMOD (D : ℤ)]} := by
    intro r
    ext n
    simp [latResidueSet, hSdef, hDm, Fin.forall_fin_one]
  -- the off-centre hypothesis
  have hOff : ∀ r : Fin 1 → ℤ, ∀ t ∈ latFundamental Dm,
      ‖latFourier ν S Dm r t‖ ≤ Aoff * L ^ (7 : ℝ) * Real.exp (-coff * L * ‖t‖ ^ 2) := by
    refine latticeTorusOffCentre_holds 1 le_rfl Dm (fun _ => hD) ℕ ν S Measurable.of_discrete
      Aoff 7 coff L hcoff.le hL0 ?_
    intro t i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h1 := hoff (t 0)
    rw [plawExpect_eq_integral] at h1
    have h2 : L ^ (7 : ℝ) = L ^ (7 : ℕ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2]
    simpa [hSdef, hDm, Fin.sum_univ_one] using h1
  -- the central hypothesis
  have hCen : ∀ r : Fin 1 → ℤ, ∀ t : Fin 1 → ℝ, ‖t‖ ≤ K * Real.sqrt (Real.log L / L) →
      ‖latFourier ν S Dm r t -
          (latMass ν S Dm r : ℂ) * e (∑ i, t i * m i) *
            (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℂ)‖ ≤
        Aoff * (w' * ‖t‖ + 0) := by
    intro r t ht
    set x := t 0 with hxdef
    have hxt : |x| ≤ ‖t‖ := by
      have := norm_le_pi_norm t 0
      rwa [Real.norm_eq_abs] at this
    have hx : |x| ≤ K * Real.sqrt (Real.log L / L) := hxt.trans ht
    have hLF : latFourier ν S Dm r t =
        plawExpect ps X (fun n => if z n ≡ r 0 [ZMOD (D : ℤ)] then e (x * z n) else 0) := by
      rw [plawExpect_ite_eq_setIntegral, ← hset r]
      unfold latFourier
      simp [hSdef, Fin.sum_univ_one, hxdef]
      rfl
    have hLM : (latMass ν S Dm r : ℂ) =
        plawExpect ps X (fun n => if z n ≡ r 0 [ZMOD (D : ℤ)] then (1 : ℂ) else 0) := by
      rw [plawExpect_ite_eq_setIntegral, ← hset r, setIntegral_const, Complex.real_smul,
        mul_one]
      rfl
    have hem : e (∑ i, t i * m i) = e (μ * L * x) := by
      congr 1; simp only [hm, Fin.sum_univ_one, hxdef]; ring
    have hex : (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℂ) =
        (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ) := by
      rw [hq t, Fin.sum_univ_one]; congr 3; ring
    rw [hLF, hLM, hem, hex, plaw_residue_expand ps X hD z (r 0),
      plaw_residue_expand ps X hD z (r 0)]
    simp only [mul_one]
    set G : ℂ := e (μ * L * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ) with hG
    have hfac : (D : ℂ)⁻¹ * ∑ a ∈ range D, e (-((a : ℝ) * (r 0 : ℤ) / D)) *
          plawExpect ps X (fun n => plltChi D z a n * e (x * z n)) -
        (D : ℂ)⁻¹ * (∑ a ∈ range D, e (-((a : ℝ) * (r 0 : ℤ) / D)) *
          plawExpect ps X (fun n => plltChi D z a n)) * e (μ * L * x) *
            (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ) =
        (D : ℂ)⁻¹ * ∑ a ∈ range D, e (-((a : ℝ) * (r 0 : ℤ) / D)) *
          (plawExpect ps X (fun n => plltChi D z a n * e (x * z n)) -
            plawExpect ps X (plltChi D z a) * e (μ * L * x) *
              (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hfac]
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have hsum : ‖∑ a ∈ range D, e (-((a : ℝ) * (r 0 : ℤ) / D)) *
          (plawExpect ps X (fun n => plltChi D z a n * e (x * z n)) -
            plawExpect ps X (plltChi D z a) * e (μ * L * x) *
              (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ))‖ ≤
        D * (Ac * w * |x|) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ a ∈ range D, ‖e (-((a : ℝ) * (r 0 : ℤ) / D)) *
          (plawExpect ps X (fun n => plltChi D z a n * e (x * z n)) -
            plawExpect ps X (plltChi D z a) * e (μ * L * x) *
              (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ))‖ ≤ Ac * w * |x| := by
        intro a ha
        rw [norm_mul, norm_e, one_mul]
        exact hcen' a (Finset.mem_range.1 ha) x hx
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : (D : ℝ)⁻¹ * ‖∑ a ∈ range D, e (-((a : ℝ) * (r 0 : ℤ) / D)) *
          (plawExpect ps X (fun n => plltChi D z a n * e (x * z n)) -
            plawExpect ps X (plltChi D z a) * e (μ * L * x) *
              (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ))‖ ≤ Ac * w * |x| := by
      calc _ ≤ (D : ℝ)⁻¹ * (D * (Ac * w * |x|)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = Ac * w * |x| := by field_simp
    refine h1.trans ?_
    have h2 : Aoff * (w' * ‖t‖ + 0) = Ac * w * ‖t‖ := by
      rw [hw', add_zero]; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left hxt (by positivity)
  -- the lattice inversion
  have hlat := hCerr L hL3 ℕ ν (plawMeasure_univ ps hX2).le S Measurable.of_discrete m Sig
    (Matrix.diagonal_transpose _) (fun x => ⟨(hq x).ge, (hq x).le⟩) w' 0 hw'0 le_rfl hOff hCen
    (fun _ => k)
  have hpre : S ⁻¹' {fun _ => k} = {n | z n = k} := by
    ext n
    simp [hSdef, funext_iff]
  have hmass : latMass ν S Dm (fun _ => k) = plawProb ps X (fun n => z n ≡ k [ZMOD (D : ℤ)]) := by
    unfold latMass
    rw [hset]
    exact plawMeasure_eq_plawProb ps X _
  rw [hpre, plawMeasure_eq_plawProb, hmass, latGaussMain_one D _ μ σsq L hσL k] at hlat
  refine hlat.trans ?_
  -- the error
  set T : ℝ := K * Real.sqrt (t / L) with hTdef
  have hT2 : T ^ 2 = K ^ 2 * (t / L) := by
    rw [hTdef, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hL0.le)]
  have hw9 : (w : ℝ) ≤ 2 * t ^ 9 := by
    have h1 : (w : ℝ) ≤ t ^ 9 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ t ^ 9 := one_le_pow₀ ht1'
    linarith
  have ht10 : t ^ 10 ≤ t ^ 12 := pow_le_pow_right₀ ht1' (by norm_num)
  have ht12 : 1 ≤ t ^ 12 := one_le_pow₀ ht1'
  have hLM : L ^ (-(10 : ℝ)) ≤ t ^ 12 / L := by
    have h1 : L ^ (-(10 : ℝ)) ≤ L ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right ht12 hL0.le
  have hwT : w' * T ^ (1 + 1) ≤ 2 * (Ac / Aoff) * K ^ 2 * (t ^ 12 / L) := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, hT2, hw']
    have hAA : 0 ≤ Ac / Aoff := by positivity
    have e1 : Ac / Aoff * w * (K ^ 2 * (t / L)) = (Ac / Aoff) * K ^ 2 * (w * t / L) := by ring
    rw [e1]
    have h1 : (w : ℝ) * t / L ≤ 2 * t ^ 10 / L := by
      apply div_le_div_of_nonneg_right _ hL0.le
      have : (w : ℝ) * t ≤ 2 * t ^ 9 * t := mul_le_mul_of_nonneg_right hw9 (by linarith)
      linarith [show 2 * t ^ 9 * t = 2 * t ^ 10 by ring]
    have h2 : 2 * t ^ 10 / L ≤ 2 * (t ^ 12 / L) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht10 hL0.le) (by norm_num)
    calc (Ac / Aoff) * K ^ 2 * (w * t / L) ≤ (Ac / Aoff) * K ^ 2 * (2 * (t ^ 12 / L)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 2 * (Ac / Aoff) * K ^ 2 * (t ^ 12 / L) := by ring
  have hE0 : 0 ≤ w' * T ^ (1 + 1) + 0 * T ^ 1 + L ^ (-(10 : ℝ)) := by
    have : 0 ≤ L ^ (-(10 : ℝ)) := Real.rpow_nonneg hL0.le _
    positivity
  have hE : w' * T ^ (1 + 1) + 0 * T ^ 1 + L ^ (-(10 : ℝ)) ≤
      (2 * (Ac / Aoff) * K ^ 2 + 1) * (t ^ 12 / L) := by
    have : (2 * (Ac / Aoff) * K ^ 2 + 1) * (t ^ 12 / L) =
        2 * (Ac / Aoff) * K ^ 2 * (t ^ 12 / L) + t ^ 12 / L := by ring
    rw [this, zero_mul, add_zero]
    exact add_le_add hwT hLM
  calc Cerr * (w' * T ^ (1 + 1) + 0 * T ^ 1 + L ^ (-(10 : ℝ)))
      ≤ max Cerr 0 * (w' * T ^ (1 + 1) + 0 * T ^ 1 + L ^ (-(10 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hE0
    _ ≤ max Cerr 0 * ((2 * (Ac / Aoff) * K ^ 2 + 1) * (t ^ 12 / L)) :=
        mul_le_mul_of_nonneg_left hE (le_max_right _ _)
    _ = max Cerr 0 * (2 * (Ac / Aoff) * K ^ 2 + 1) * t ^ 12 / L := by ring

end GelfondSarnak.LocalLaws
