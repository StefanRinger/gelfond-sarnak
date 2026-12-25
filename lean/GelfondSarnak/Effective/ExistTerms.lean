import GelfondSarnak.Effective.Interface

/-!
# Effective savings: termination of the search, real values of the certificate terms

Paper: e:effective. Auxiliary facts for `effCert_exists_of_gap`: the form of `effCheck` as a
conjunction of propositions, the values of torus characters in real coordinates, rational polar
coordinates of the coefficients of a trigonometric polynomial, the limits of the rational term
enclosures as the precision grows, and a rational lower bound of `θ^{h/2}` that is verified on
powers.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology
open scoped BigOperators

variable {d : ℕ}

/-! ### The check as a proposition -/

/-- Paper: e:effective. The Boolean check is the conjunction of its tests. -/
theorem effEx_check_iff (σ : Substitution (Fin d)) (base : EffBase d) (c : EffCert d) :
    effCheck σ base c = true ↔
      effAux σ c.B = true ∧
      (1 ≤ c.h ∧ 1 ≤ c.N ∧ 1 ≤ c.n ∧ 1 ≤ c.g ∧ 1 ≤ c.j ∧ 0 < c.s ∧ 0 < c.kappa) ∧
      (∀ t ∈ c.terms, 0 ≤ t.amp ∧ effKindOK σ base c.n (c.h * c.g) t.freq t.kind = true) ∧
      (∀ i : Fin d, c.s ^ (2 * c.j) ≤
        (((certLengths σ (c.h * c.j)).getD i.val 0 : ℕ) : ℚ)) ∧
      (∀ m : Fin d → Fin c.N,
        certSqrtUp (certGridSq σ c.h c.N c.P m) c.P / c.s +
            4 * ((certLipCount σ c.h : ℚ) / c.s + c.lip) / c.N ≤
          (c.terms.map fun t => t.lower c.N c.P m).sum) ∧
      (∀ m : Fin d → Fin c.N,
        (c.terms.map fun t => t.meanUp c.N c.P m).sum + 4 * c.lip / c.N ≤ 1 - c.kappa) := by
  unfold effCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-! ### Characters in real coordinates -/

/-- A torus character at a point with real coordinates. -/
theorem effEx_torusPhase (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusPhase k (certTorus x) =
      Complex.exp (((2 * Real.pi * ∑ a, (k a : ℝ) * x a : ℝ) : ℂ) * Complex.I) := by
  change (∏ i, (fourier (k i) ((x i : ℝ) : FrequencyCircle) : ℂ)) = _
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_one]; ring

/-- The coefficient `r e(φ)` with rational polar coordinates. -/
def effExCoeff (r φ : ℚ) : ℂ :=
  (r : ℂ) * Complex.exp (((2 * Real.pi * (φ : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The real part of `r e(φ)` is `r cos (2π φ)`. -/
theorem effExCoeff_re (r φ : ℚ) :
    (effExCoeff r φ).re = (r : ℝ) * Real.cos (2 * Real.pi * (φ : ℝ)) := by
  rw [effExCoeff, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The real part of `r e(φ) e(k x)` is `r cos (2π (k x + φ))`. -/
theorem effExCoeff_mul_re (r φ : ℚ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    (effExCoeff r φ * torusPhase k (certTorus x)).re =
      (r : ℝ) * Real.cos (2 * Real.pi * (∑ a, (k a : ℝ) * x a + (φ : ℝ))) := by
  rw [effExCoeff, effEx_torusPhase, mul_assoc, ← Complex.exp_add, ← Complex.ofReal_ratCast,
    Complex.re_ofReal_mul, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  congr 2; ring

/-- Every complex number is a limit of numbers `r e(φ)` with rational `r ≥ 0` and `φ`. -/
theorem effEx_polar (c : ℂ) (η : ℝ) (hη : 0 < η) :
    ∃ r φ : ℚ, 0 ≤ r ∧ ‖c - effExCoeff r φ‖ ≤ η := by
  set φ₀ : ℝ := c.arg / (2 * Real.pi)
  have hc : (‖c‖ : ℂ) * Complex.exp (((2 * Real.pi * φ₀ : ℝ) : ℂ) * Complex.I) = c := by
    have : 2 * Real.pi * φ₀ = c.arg := by
      simp only [φ₀]; field_simp
    rw [this]; exact Complex.norm_mul_exp_arg_mul_I c
  have hcont : Continuous fun p : ℝ × ℝ =>
      ((p.1 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * p.2 : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hev := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (‖c‖, φ₀))) η hη
  obtain ⟨δ, hδ, h⟩ := hev
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ‖c‖ < ‖c‖ + δ by linarith)
  obtain ⟨φ, hφ0, hφ1⟩ := exists_rat_btwn (show φ₀ < φ₀ + δ by linarith)
  refine ⟨r, φ, ?_, ?_⟩
  · exact_mod_cast (norm_nonneg c).trans hr0.le
  · have hd : dist ((r : ℝ), (φ : ℝ)) (‖c‖, φ₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h1 := (h hd).le
    simp only [hc] at h1
    rw [dist_comm, dist_eq_norm] at h1
    simpa only [effExCoeff, Complex.ofReal_ratCast] using h1

/-! ### Limits of the rational enclosures -/

/-- The rational phase at a grid point is the phase in real coordinates. -/
theorem effEx_phaseAt_cast (t : EffTerm d) (N : ℕ) (m : Fin d → Fin N) :
    ((t.phaseAt N m : ℚ) : ℝ) = ∑ a, (t.freq a : ℝ) * certGridPt m a + (t.shift : ℝ) := by
  simp only [EffTerm.phaseAt, certGridPt]
  push_cast
  rw [Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Paper: e:effective. The rational lower bounds of a term converge to the term. -/
theorem effEx_lower_tendsto (t : EffTerm d) (N : ℕ) (m : Fin d → Fin N) :
    Tendsto (fun P => (t.lower N P m : ℝ)) atTop
      (𝓝 (effExCoeff t.amp t.shift * torusPhase t.freq (certTorus (certGridPt m))).re) := by
  have h := ((certCosUp_tendsto (t.phaseAt N m + 1 / 2)).const_mul (t.amp : ℝ)).neg
  have e : -((t.amp : ℝ) * Real.cos (2 * Real.pi * ((t.phaseAt N m + 1 / 2 : ℚ) : ℝ))) =
      (effExCoeff t.amp t.shift * torusPhase t.freq (certTorus (certGridPt m))).re := by
    rw [effExCoeff_mul_re, ← effEx_phaseAt_cast]
    have : 2 * Real.pi * ((t.phaseAt N m + 1 / 2 : ℚ) : ℝ) =
        2 * Real.pi * (t.phaseAt N m : ℝ) + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi]; ring
  rw [e] at h
  refine h.congr fun P => ?_
  simp only [EffTerm.lower]; push_cast; ring

/-- Paper: e:effective. The rational upper bounds of the nonlacunary parts converge. -/
theorem effEx_meanUp_tendsto (t : EffTerm d) (N : ℕ) (m : Fin d → Fin N) :
    Tendsto (fun P => (t.meanUp N P m : ℝ)) atTop
      (𝓝 (effMeanPart t.kind (effExCoeff t.amp t.shift) t.freq (certTorus (certGridPt m)))) := by
  obtain ⟨k, r, φ, κ⟩ := t
  cases κ with
  | free =>
      simp only [effMeanPart, EffTerm.meanUp]
      have h := (certCosUp_tendsto ((⟨k, r, φ, .free⟩ : EffTerm d).phaseAt N m)).const_mul (r : ℝ)
      rw [effEx_phaseAt_cast] at h
      rw [effExCoeff_mul_re]
      refine h.congr fun P => ?_
      push_cast; rfl
  | zero b =>
      simp only [effMeanPart, EffTerm.meanUp]
      rw [effExCoeff_re]
      refine ((certCosUp_tendsto φ).const_mul (r : ℝ)).congr fun P => ?_
      push_cast; rfl
  | perron => simp [effMeanPart, EffTerm.meanUp]
  | eigen b => simp [effMeanPart, EffTerm.meanUp]

/-! ### The rational lower bound of `θ^{h/2}` -/

/-- Paper: e:effective. A rational `s < θ^{h/2}` as close as desired, whose defining inequality
`s^(2j) ≤ min_i |σ^{hj}(i)|` holds for some exponent `j ≥ 1`. -/
theorem effEx_root (σ : Substitution (Fin d)) (θ : ℝ) (hθ : IsPositivePerronValue σ θ)
    [Nonempty (Fin d)] (h : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (s : ℚ) (j : ℕ), 0 < s ∧ 1 ≤ j ∧
      1 / (s : ℝ) ≤ θ ^ (-((h : ℝ) / 2)) + η ∧
      ∀ i : Fin d, s ^ (2 * j) ≤ (((certLengths σ (h * j)).getD i.val 0 : ℕ) : ℚ) := by
  have hθ0 : 0 < θ := lt_trans one_pos hθ.1
  set A := θ ^ ((h : ℝ) / 2) with hAdef
  have hA : 0 < A := Real.rpow_pos_of_pos hθ0 _
  have hAinv : θ ^ (-((h : ℝ) / 2)) = 1 / A := by rw [Real.rpow_neg hθ0.le, one_div]
  have hτ : 1 / (1 / A + η) < A := by
    rw [div_lt_iff₀ (by positivity), mul_add, mul_one_div_cancel hA.ne']
    linarith [mul_pos hA hη]
  obtain ⟨s, hs0, hs1⟩ := exists_rat_btwn hτ
  have hτ0 : 0 < 1 / (1 / A + η) := by positivity
  have hs : (0 : ℝ) < s := hτ0.trans hs0
  have hθh : 0 < θ ^ h := pow_pos hθ0 h
  have hsq : (s : ℝ) ^ 2 < θ ^ h := by
    rw [← certRpow_sq θ hθ0 h]; exact pow_lt_pow_left₀ hs1 hs.le two_ne_zero
  obtain ⟨ρ, hρ, hlen⟩ := certLength_ge_pow σ θ hθ
  set lam := (s : ℝ) ^ 2 / θ ^ h
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam < 1 := by rw [div_lt_one hθh]; exact hsq
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hρ hlam1
  have hlamk : lam ^ (k₀ + 1) < ρ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hlam0 hlam1.le (Nat.le_succ k₀)) hk₀
  refine ⟨s, k₀ + 1, by exact_mod_cast hs, Nat.le_add_left 1 k₀, ?_, fun i => ?_⟩
  · rw [hAinv]
    rw [div_lt_iff₀ (by positivity)] at hs0
    rw [div_le_iff₀ hs]; linarith
  · rw [certLengths_getD, ← Rat.cast_le (K := ℝ)]; push_cast
    have hθhk : 0 < θ ^ (h * (k₀ + 1)) := pow_pos hθ0 _
    have e : (s : ℝ) ^ (2 * (k₀ + 1)) = lam ^ (k₀ + 1) * θ ^ (h * (k₀ + 1)) := by
      simp only [lam]
      rw [div_pow, pow_mul, pow_mul, div_mul_cancel₀ _ (pow_pos hθh _).ne']
    rw [e]
    exact (mul_le_mul_of_nonneg_right hlamk.le hθhk.le).trans (hlen (h * (k₀ + 1)) i)

end GelfondSarnak.Spectral
