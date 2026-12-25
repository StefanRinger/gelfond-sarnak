import GelfondSarnak.LocalLaws.RankGridNorm
import GelfondSarnak.LocalLaws.RankGridDyadic
import GelfondSarnak.LocalLaws.RankGridParam

/-!
# The inner phase bound (cllt:pinnerphase)

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraph "Nonzero modes":
"Expand the class into rational linear phases of total absolute coefficient one. The leading
coefficient at degree `s` is `A₀λ/c + k_s·α/T₁ + 1_{s=1}q/T₁`. Take `R' = β^{w/(1000d(s+1))}`
and `Y ≥ X/(2R')`. If `k_s ≠ 0`, the latter two terms together have distance to any rational
of denominator `≤ R'` at least `≫ (T₁(R')^dH^{(d−1)C'})^{−1}` by the algebraic norm […]. This
dominates both `|A₀λ/c|` and `R'Y^{−s}` since `log H = O(t⁵) = o(w)`. If `k_s = 0`, two distinct
rationals have distance at least `1/(T₁R')`, which again suffices. At the identical rational we
need `Y^s|A₀λ/c| > R'`, and this follows from (cllt:pinner) […]. Lemma
`a:classical-prime-minor-leading` for `s ≥ 2` and Lemma `a:linear-minor` for `s = 1` apply
[…]. After summing lengths, the smaller segment costs `O(log(2X)/R')` in normalized
expectations. All fixed powers of `log(2X)` are absorbed into the exponential saving."

Here `R' = exp(w log β/M)` with `M = 2(d + s + 1)` (any fixed `M ≥ 2(d + s + 1)` works; the
paper's `1000d(s+1)` is one such choice), and the dyadic minor-arc bound is
`rgrid_dyadic_minor` (from `PisotNumeration.cterm_minor_five`, the bound of
`a:classical-prime-minor-leading` and `a:linear-minor` for all five weights).

* `rgrid_gap`: the three cases of the rational approximation of the leading coefficient;
* `rgrid_pinnerphase`: part (ii) of `PlltInnerPhaseStatement`;
* `plltInnerPhase_holds : PlltInnerPhaseStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Filter Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: (cllt:pinnerphase), the rational approximations of the leading coefficient
`λ + (k·α + q)/T₁`: for `q' ≤ R` its distance to `num/q'` is at least
`min(c_L R^{−d}H_A^{−d}/2, (H_AR)^{−1}/2, γ_c)`, where `c_L` is the constant of the Liouville
bound `calg_liouville`, `H_A ≥ T₁, |k_p|` and `|λ| ≥ γ_c`. -/
theorem rgrid_gap {cL : ℝ}
    (hliou : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 →
      cL ≤ distZ (∑ i, (k i : ℝ) * β ^ ((i : ℕ) + 1)) * ‖k‖ ^ (dimP β - 1))
    (hcL : 0 < cL) {R HA lam γc : ℝ} (hR : 1 ≤ R) (hHA : 1 ≤ HA) {T₁ : ℕ} {q : ℤ}
    {k : Fin (dimP β - 1) → ℤ} (hT : 1 ≤ T₁) (hTA : (T₁ : ℝ) ≤ HA)
    (hk : ∀ p, (|k p| : ℝ) ≤ HA)
    (hlam_a : |lam| ≤ cL / 2 * (R ^ dimP β * HA ^ dimP β)⁻¹)
    (hlam_b : |lam| ≤ (HA * R)⁻¹ / 2) (hlam_c : γc ≤ |lam|) :
    ∀ (num : ℤ) (q' : ℕ), 1 ≤ q' → (q' : ℝ) ≤ R →
      min (min (cL / 2 * (R ^ dimP β * HA ^ dimP β)⁻¹) ((HA * R)⁻¹ / 2)) γc ≤
        |lam + ((∑ p, (k p : ℝ) * β ^ ((p : ℕ) + 1)) + q) / T₁ - (num : ℝ) / (q' : ℝ)| := by
  intro num q' hq' hq'R
  set kα : ℝ := ∑ p, (k p : ℝ) * β ^ ((p : ℕ) + 1) with hkα
  have hT0 : (0 : ℝ) < T₁ := by exact_mod_cast hT
  have hq0 : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hHA0 : 0 < HA := by linarith
  have hR0 : 0 < R := by linarith
  -- the rational part
  have hθ : (kα + q) / T₁ - (num : ℝ) / q' =
      ((q' : ℝ) * kα - ((T₁ * num - q' * q : ℤ) : ℝ)) / (T₁ * q') := by
    push_cast
    field_simp
    ring
  have hsplit : lam + (kα + q) / T₁ - (num : ℝ) / q' =
      lam + ((kα + q) / T₁ - (num : ℝ) / q') := by ring
  rw [hsplit]
  by_cases hk0 : k = 0
  · -- `k = 0`: the class phase `q/T₁`
    have hkα0 : kα = 0 := by
      rw [hkα]; simp [hk0]
    rw [hθ, hkα0, mul_zero, zero_sub]
    by_cases heq : T₁ * num - q' * q = 0
    · rw [heq, Int.cast_zero, neg_zero, zero_div, add_zero]
      exact (min_le_right _ _).trans hlam_c
    · have h1 : (1 : ℝ) ≤ |((T₁ * num - q' * q : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs heq
      have h2 : (HA * R)⁻¹ ≤ |-((T₁ * num - q' * q : ℤ) : ℝ) / (T₁ * q')| := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < T₁ * q'),
          le_div_iff₀ (by positivity)]
        have h3 : (T₁ : ℝ) * q' ≤ HA * R := mul_le_mul hTA hq'R hq0.le hHA0.le
        calc (HA * R)⁻¹ * (T₁ * q') ≤ (HA * R)⁻¹ * (HA * R) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
          _ ≤ _ := h1
      have h4 : |-((T₁ * num - q' * q : ℤ) : ℝ) / (T₁ * q')| - |lam| ≤
          |lam + -((T₁ * num - q' * q : ℤ) : ℝ) / (T₁ * q')| := by
        have := abs_sub_abs_le_abs_sub (-((T₁ * num - q' * q : ℤ) : ℝ) / (T₁ * q')) (-lam)
        rw [abs_neg, sub_neg_eq_add, add_comm] at this
        exact this
      refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
      linarith
  · -- `k ≠ 0`: the Liouville bound for the row `q'k`
    set row : Fin (dimP β - 1) → ℤ := fun p => (q' : ℤ) * k p with hrow
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hk0
    have hrow0 : row ≠ 0 := by
      intro h
      have := congrFun h p₀
      simp only [hrow, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h' | h'
      · have : (q' : ℤ) ≥ 1 := by exact_mod_cast hq'
        omega
      · exact hp₀ h'
    have hd : 1 ≤ dimP β := by have := p₀.2; omega
    have hL := hliou row hrow0
    have hsum : ∑ i, (row i : ℝ) * β ^ ((i : ℕ) + 1) = (q' : ℝ) * kα := by
      rw [hkα, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hrow]; push_cast; ring
    rw [hsum] at hL
    have hnorm1 : 1 ≤ ‖row‖ := calg_one_le_norm hrow0
    have hnorm2 : ‖row‖ ≤ R * HA := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
      rw [Int.norm_eq_abs]
      simp only [hrow]
      push_cast
      rw [abs_mul, abs_of_pos hq0]
      exact mul_le_mul hq'R (hk p) (abs_nonneg _) hR0.le
    -- distance to the integer `T₁num − q'q`
    have hdist : distZ ((q' : ℝ) * kα) ≤ |(q' : ℝ) * kα - ((T₁ * num - q' * q : ℤ) : ℝ)| :=
      round_le _ _
    have hpowpos : 0 < ‖row‖ ^ (dimP β - 1) := by positivity
    have hdZ : cL / (R * HA) ^ (dimP β - 1) ≤ distZ ((q' : ℝ) * kα) := by
      have h1 : cL / ‖row‖ ^ (dimP β - 1) ≤ distZ ((q' : ℝ) * kα) := by
        rw [div_le_iff₀ hpowpos]; exact hL
      refine le_trans ?_ h1
      exact div_le_div_of_nonneg_left hcL.le hpowpos
        (pow_le_pow_left₀ (by linarith) hnorm2 _)
    have hθlow : cL * (R ^ dimP β * HA ^ dimP β)⁻¹ ≤
        |((q' : ℝ) * kα - ((T₁ * num - q' * q : ℤ) : ℝ)) / (T₁ * q')| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < T₁ * q')]
      have hden : (T₁ : ℝ) * q' ≤ HA * R := mul_le_mul hTA hq'R hq0.le hHA0.le
      have hpow : R ^ dimP β * HA ^ dimP β = (R * HA) ^ (dimP β - 1) * (HA * R) := by
        rw [← mul_pow, show dimP β = (dimP β - 1) + 1 by omega, pow_succ]
        rw [show dimP β - 1 + 1 - 1 = dimP β - 1 by omega]; ring
      rw [hpow, ← div_eq_mul_inv, div_mul_eq_div_div]
      have hA1 : 0 < (R * HA) ^ (dimP β - 1) := by positivity
      calc cL / (R * HA) ^ (dimP β - 1) / (HA * R)
          ≤ distZ ((q' : ℝ) * kα) / (HA * R) :=
            div_le_div_of_nonneg_right hdZ (by positivity)
        _ ≤ |(q' : ℝ) * kα - ((T₁ * num - q' * q : ℤ) : ℝ)| / (HA * R) :=
            div_le_div_of_nonneg_right hdist (by positivity)
        _ ≤ |(q' : ℝ) * kα - ((T₁ * num - q' * q : ℤ) : ℝ)| / (T₁ * q') :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    rw [hθ]
    set z := ((q' : ℝ) * kα - ((T₁ * num - q' * q : ℤ) : ℝ)) / (T₁ * q')
    have h4 : |z| - |lam| ≤ |lam + z| := by
      have := abs_sub_abs_le_abs_sub z (-lam)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      exact this
    refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    have : cL / 2 * (R ^ dimP β * HA ^ dimP β)⁻¹ =
        cL * (R ^ dimP β * HA ^ dimP β)⁻¹ - cL / 2 * (R ^ dimP β * HA ^ dimP β)⁻¹ := by ring
    linarith


set_option maxHeartbeats 1000000 in
/-- Paper: (cllt:pinnerphase), part (ii) of `PlltInnerPhaseStatement`. -/
theorem rgrid_pinnerphase (hP : IsPisot β) (s : ℕ) (hs : 1 ≤ s) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c₁ C X₀ : ℝ, 0 < c₁ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (T₁ : ℕ) (q : ℤ) (k : Fin (dimP β - 1) → ℤ) (lam : ℝ) (Q : Polynomial ℝ),
        1 ≤ T₁ → (T₁ : ℝ) ≤ innerH β s X ^ A →
        (∀ p, (|k p| : ℝ) ≤ innerH β s X ^ A) →
        (β ^ innerLen β s X)⁻¹ * β ^ innerW β s X * (innerH β s X ^ A)⁻¹ ≤ |lam| →
        |lam| ≤ (β ^ innerW β s X)⁻¹ * innerH β s X ^ A →
        Q.natDegree ≤ s →
        Q.coeff s = lam + ((∑ p, (k p : ℝ) * β ^ ((p : ℕ) + 1)) + q) / T₁ →
        ∀ primeStarts : Bool,
          ‖plawExpect primeStarts X (fun n => e (Q.eval (n : ℝ)))‖ ≤
            C * Real.exp (-c₁ * innerW β s X) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set lb := Real.log β with hlb
  have hlb0 : 0 < lb := Real.log_pos hβ
  obtain ⟨Kd, cd, Ad, hKd, hcd, hdy⟩ := rgrid_dyadic_minor s hs
  obtain ⟨cL, hcL, hliou⟩ := calg_liouville (β := β)
  set d : ℕ := dimP β with hd
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set M : ℝ := 2 * ((d : ℝ) + s + 1) with hM
  have hM0 : 0 < M := by positivity
  set c' : ℝ := min cd 1 with hc'
  have hc'0 : 0 < c' := lt_min hcd one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hc'd : c' ≤ cd := min_le_left _ _
  set c₁ : ℝ := c' * lb / (2 * M) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set κ : ℝ := 1 + Real.log 2 + lb with hκ
  have hκ1 : 1 ≤ κ := by linarith
  set lc : ℝ := |Real.log (cL / 2)| with hlc
  set lk : ℝ := |Real.log κ| with hlk
  have hlc0 : 0 ≤ lc := abs_nonneg _
  have hlk0 : 0 ≤ lk := abs_nonneg _
  set C5 : ℝ := 6 / Real.log 2 * (1 + 2 * Kd) with hC5
  have hC50 : 0 < C5 := by positivity
  have hAd0 : (0 : ℝ) ≤ (Ad : ℝ) + 2 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  -- the eventual inequalities in `t`
  have eP1 := rgrid_ev_poly (Real.log 2) (lb / M) (by positivity)
  have eE2 := rgrid_ev_exp (2 * lb / M + Real.log 3) (lb / s) (by positivity)
  have eP4 := rgrid_ev_poly (A * ((d : ℝ) + 1) * lb + lc) (lb / 2) (by positivity)
  have eP5 := rgrid_ev_poly (2 * A * lb + Real.log 2) (lb / 2) (by positivity)
  have eE6a := rgrid_ev_exp ((1 + (d : ℝ) + s) * lb / M + (d : ℝ) * A * lb + lc + 1) lb hlb0
  have eE6b := rgrid_ev_exp ((2 + (s : ℝ)) * lb / M + A * lb + Real.log 2 + 1) lb hlb0
  have eP6c := rgrid_ev_poly (A * lb + lb + 1) (lb / 2) (by positivity)
  have eP7a := rgrid_ev_poly (((Ad : ℝ) + 2) * (lk + 1)) (c' * lb / (2 * M)) (by positivity)
  have eE7b := rgrid_ev_exp (((Ad : ℝ) + 2) * (lk + 1) + c₁) (lb / (8 * s)) (by positivity)
  have hev := (rgrid_param_facts hβ hs).and ((rgrid_tendsto_innerT hβ hs).eventually
    ((eventually_ge_atTop (1 : ℝ)).and (eP1.and (eE2.and (eP4.and (eP5.and (eE6a.and
      (eE6b.and (eP6c.and (eP7a.and eE7b))))))))))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hev
  refine ⟨c₁, 2 * C5, X₀, hc₁0, fun X hX => ?_⟩
  obtain ⟨⟨hX1, ht0, hLe, hlogX, -, hu1, hu2, hw1, hw2, hh1, hh2, hH⟩, ht1, f1, f2, f4, f5,
    f6a, f6b, f6c, f7a, f7b⟩ := hX₀ X hX
  intro T₁ q k lam Q hT hTA hk hlo hup hdeg hcoef ps
  simp only [← hlb] at hlogX hH
  set t := innerT β s X with ht
  set L := plawL β s X with hL
  set U : ℝ := (innerU β s X : ℝ) with hU
  set W : ℝ := (innerW β s X : ℝ) with hW
  set hl : ℝ := (innerLen β s X : ℝ) with hhl
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ L := by rw [hLe]; exact Real.one_le_exp ht0
  -- polynomial majorants
  have ht5 : t ≤ t ^ 5 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
  have ht59 : t ^ 5 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  have hUP5 : U ≤ t ^ 5 + t + 1 := by linarith
  have hUP9 : U ≤ t ^ 9 + t + 1 := by linarith
  have hWP9 : W ≤ t ^ 9 + t + 1 := by linarith
  have h1P5 : 1 ≤ t ^ 5 + t + 1 := by linarith
  have h9pos : 0 ≤ t ^ 9 := by positivity
  have h5pos : 0 ≤ t ^ 5 := by positivity
  have h1P9 : 1 ≤ t ^ 9 + t + 1 := by linarith
  have htP5 : t ≤ t ^ 5 + t + 1 := by linarith
  have htP9 : t ≤ t ^ 9 + t + 1 := by linarith
  have ht9W : t ^ 9 ≤ W := hw1
  -- the basic scales
  set ω : ℝ := W * lb with hω
  have hω0 : 0 ≤ ω := by positivity
  set ρ : ℝ := ω / M with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρω : ∀ a : ℝ, 0 ≤ a → a ≤ M / 2 → a * ρ ≤ ω / 2 := by
    intro a ha haM
    rw [hρ, mul_div_assoc', div_le_div_iff₀ hM0 (by norm_num)]
    have := mul_le_mul_of_nonneg_right haM hω0
    linarith
  have hdρ : (d : ℝ) * ρ ≤ ω / 2 := hρω _ hd0 (by rw [hM]; linarith)
  have hsρ : (1 + (s : ℝ)) * ρ ≤ ω / 2 := hρω _ (by positivity) (by rw [hM]; linarith)
  have h1ρ : (1 : ℝ) * ρ ≤ ω / 2 := hρω _ zero_le_one (by rw [hM]; linarith)
  have hlogXs : (s : ℝ) * Real.log X = L * lb := by
    rw [hlogX]; field_simp
  have hlogX' : Real.log X = L * lb / s := hlogX
  -- the derived exponent inequalities
  have F1 : Real.log 2 ≤ ρ := by
    have h1 : lb / M * t ^ 9 ≤ lb / M * W := mul_le_mul_of_nonneg_left ht9W (by positivity)
    have h2 : Real.log 2 ≤ Real.log 2 * (t ^ 5 + t + 1) := le_mul_of_one_le_right hl2.le h1P5
    have h3 : lb / M * W = ρ := by rw [hρ, hω]; ring
    linarith
  have F2 : 2 * ρ + Real.log 3 ≤ Real.log X := by
    have h1 : 2 * ρ ≤ 2 * lb / M * (t ^ 9 + t + 1) := by
      rw [hρ, hω, show 2 * (W * lb / M) = 2 * lb / M * W by ring]
      exact mul_le_mul_of_nonneg_left hWP9 (by positivity)
    have h2 : Real.log 3 ≤ Real.log 3 * (t ^ 9 + t + 1) := le_mul_of_one_le_right hl3.le h1P9
    have h3 : Real.log X = lb / s * Real.exp t := by
      rw [hlogX', hLe]; ring
    linarith
  have F4 : A * ((d : ℝ) + 1) * U * lb + lc ≤ ω / 2 := by
    have h1 : A * ((d : ℝ) + 1) * lb * U ≤ A * ((d : ℝ) + 1) * lb * (t ^ 5 + t + 1) :=
      mul_le_mul_of_nonneg_left hUP5 (by positivity)
    have h2 : lc ≤ lc * (t ^ 5 + t + 1) := le_mul_of_one_le_right hlc0 h1P5
    have h3 : lb / 2 * t ^ 9 ≤ lb / 2 * W := mul_le_mul_of_nonneg_left ht9W (by positivity)
    rw [hω]; linarith
  have F5 : 2 * A * U * lb + Real.log 2 ≤ ω / 2 := by
    have h1 : 2 * A * lb * U ≤ 2 * A * lb * (t ^ 5 + t + 1) :=
      mul_le_mul_of_nonneg_left hUP5 (by positivity)
    have h2 : Real.log 2 ≤ Real.log 2 * (t ^ 5 + t + 1) := le_mul_of_one_le_right hl2.le h1P5
    have h3 : lb / 2 * t ^ 9 ≤ lb / 2 * W := mul_le_mul_of_nonneg_left ht9W (by positivity)
    rw [hω]; linarith
  have F6a : (1 + (d : ℝ) + s) * ρ + (d : ℝ) * A * U * lb + lc + 1 ≤ L * lb := by
    have h1 : (1 + (d : ℝ) + s) * ρ ≤ (1 + (d : ℝ) + s) * lb / M * (t ^ 9 + t + 1) := by
      rw [hρ, hω, show (1 + (d : ℝ) + s) * (W * lb / M) = (1 + (d : ℝ) + s) * lb / M * W by ring]
      exact mul_le_mul_of_nonneg_left hWP9 (by positivity)
    have h2 : (d : ℝ) * A * lb * U ≤ (d : ℝ) * A * lb * (t ^ 9 + t + 1) :=
      mul_le_mul_of_nonneg_left hUP9 (by positivity)
    have h3 : lc + 1 ≤ (lc + 1) * (t ^ 9 + t + 1) := le_mul_of_one_le_right (by positivity) h1P9
    rw [hLe]; linarith
  have F6b : (2 + (s : ℝ)) * ρ + A * U * lb + Real.log 2 + 1 ≤ L * lb := by
    have h1 : (2 + (s : ℝ)) * ρ ≤ (2 + (s : ℝ)) * lb / M * (t ^ 9 + t + 1) := by
      rw [hρ, hω, show (2 + (s : ℝ)) * (W * lb / M) = (2 + (s : ℝ)) * lb / M * W by ring]
      exact mul_le_mul_of_nonneg_left hWP9 (by positivity)
    have h2 : A * lb * U ≤ A * lb * (t ^ 9 + t + 1) :=
      mul_le_mul_of_nonneg_left hUP9 (by positivity)
    have h3 : Real.log 2 + 1 ≤ (Real.log 2 + 1) * (t ^ 9 + t + 1) :=
      le_mul_of_one_le_right (by positivity) h1P9
    rw [hLe]; linarith
  have F6c : A * U * lb + lb + 1 ≤ ω / 2 := by
    have h1 : A * lb * U ≤ A * lb * (t ^ 5 + t + 1) :=
      mul_le_mul_of_nonneg_left hUP5 (by positivity)
    have h2 : lb + 1 ≤ (lb + 1) * (t ^ 5 + t + 1) := le_mul_of_one_le_right (by positivity) h1P5
    have h3 : lb / 2 * t ^ 9 ≤ lb / 2 * W := mul_le_mul_of_nonneg_left ht9W (by positivity)
    rw [hω]; linarith
  have F7a : ((Ad : ℝ) + 2) * (lk + t) ≤ c₁ * W := by
    have h1 : lk + t ≤ (lk + 1) * (t ^ 5 + t + 1) := by
      have := mul_nonneg hlk0 h5pos
      have := mul_nonneg hlk0 ht0
      linarith
    have h2 : ((Ad : ℝ) + 2) * (lk + t) ≤ ((Ad : ℝ) + 2) * ((lk + 1) * (t ^ 5 + t + 1)) :=
      mul_le_mul_of_nonneg_left h1 hAd0
    have h3 : c' * lb / (2 * M) * t ^ 9 ≤ c' * lb / (2 * M) * W :=
      mul_le_mul_of_nonneg_left ht9W (by positivity)
    rw [hc₁]; linarith
  have F7b : ((Ad : ℝ) + 2) * (lk + t) + c₁ * W ≤ L * lb / (8 * s) := by
    have h1 : lk + t ≤ (lk + 1) * (t ^ 9 + t + 1) := by
      have := mul_nonneg hlk0 h9pos
      have := mul_nonneg hlk0 ht0
      linarith
    have h2 : ((Ad : ℝ) + 2) * (lk + t) ≤ ((Ad : ℝ) + 2) * ((lk + 1) * (t ^ 9 + t + 1)) :=
      mul_le_mul_of_nonneg_left h1 hAd0
    have h3 : c₁ * W ≤ c₁ * (t ^ 9 + t + 1) := mul_le_mul_of_nonneg_left hWP9 hc₁0.le
    have h4 : L * lb / (8 * s) = lb / (8 * s) * Real.exp t := by rw [hLe]; ring
    rw [h4]; linarith
  -- exponential forms
  have hpowexp : ∀ n : ℕ, β ^ n = Real.exp (n * lb) := fun n => by
    rw [Real.exp_nat_mul, hlb, Real.exp_log hβ0]
  set HA : ℝ := innerH β s X ^ A with hHAdef
  have hHA : HA = Real.exp (U * lb * A) := by rw [hHAdef, hH, ← Real.exp_mul]
  have hHA1 : 1 ≤ HA := by rw [hHA]; exact Real.one_le_exp (by positivity)
  set R : ℝ := Real.exp ρ with hRdef
  have hR1 : 1 ≤ R := Real.one_le_exp hρ0
  have hR2 : 2 ≤ R := by
    rw [hRdef, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 F1
  have hR0 : 0 < R := by linarith
  set Y0 : ℝ := X / R with hY0def
  have hXe : X = Real.exp (Real.log X) := (Real.exp_log hXpos).symm
  have hY0e : Y0 = Real.exp (Real.log X - ρ) := by
    rw [hY0def, hRdef, Real.exp_sub, ← hXe]
  have hY03 : 3 ≤ Y0 := by
    rw [hY0e, ← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_le_exp.2 (by linarith)
  have hY0X : Y0 ≤ X := by
    rw [hY0def]; exact div_le_self hXpos.le hR1
  have hRY0 : R ≤ Y0 := by
    rw [hY0e, hRdef]; exact Real.exp_le_exp.2 (by linarith)
  -- the frequency bounds
  have hup' : |lam| ≤ Real.exp (-ω + U * lb * A) := by
    refine hup.trans (le_of_eq ?_)
    rw [hHA, hpowexp, ← Real.exp_neg, ← Real.exp_add]
  have hlo' : Real.exp (-(hl * lb) + ω - U * lb * A) ≤ |lam| := by
    refine le_trans (le_of_eq ?_) hlo
    rw [hHA, hpowexp, hpowexp, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
  have hγa : cL / 2 * (R ^ d * HA ^ d)⁻¹ =
      Real.exp (Real.log (cL / 2) - d * ρ - d * (U * lb * A)) := by
    rw [hRdef, hHA, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg,
      Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity)]
    rw [show -((d : ℝ) * ρ + d * (U * lb * A)) = -(d * ρ) - d * (U * lb * A) by ring,
      Real.exp_sub, Real.exp_neg]
    field_simp
  have hγb : (HA * R)⁻¹ / 2 = Real.exp (-(U * lb * A) - ρ - Real.log 2) := by
    rw [hRdef, hHA, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_log (by norm_num)]
    field_simp
  have hlam_a : |lam| ≤ cL / 2 * (R ^ d * HA ^ d)⁻¹ := by
    rw [hγa]
    refine hup'.trans (Real.exp_le_exp.2 ?_)
    have : -lc ≤ Real.log (cL / 2) := neg_abs_le _
    linarith
  have hlam_b : |lam| ≤ (HA * R)⁻¹ / 2 := by
    rw [hγb]
    refine hup'.trans (Real.exp_le_exp.2 ?_)
    linarith
  have hTA' : (T₁ : ℝ) ≤ HA := hTA
  have hk' : ∀ p, (|k p| : ℝ) ≤ HA := hk
  have hgap := rgrid_gap (q := q) hliou hcL hR1 hHA1 hT hTA' hk' hlam_a hlam_b hlo'
  set γ : ℝ := min (min (cL / 2 * (R ^ d * HA ^ d)⁻¹) ((HA * R)⁻¹ / 2))
    (Real.exp (-(hl * lb) + ω - U * lb * A)) with hγ
  have hγ0 : 0 < γ := by
    rw [hγ]
    refine lt_min (lt_min (by positivity) (by positivity)) (Real.exp_pos _)
  have hY0s : Y0 ^ s = Real.exp (L * lb - s * ρ) := by
    rw [hY0e, ← Real.exp_nat_mul]; congr 1; rw [← hlogXs]; ring
  have hRγ : R ^ (0 + 1) < γ * Y0 ^ s := by
    rw [zero_add, pow_one, hγ, min_mul_of_nonneg _ _ (by positivity),
      min_mul_of_nonneg _ _ (by positivity), hγa, hγb, hY0s, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, hRdef]
    have hlc' : -lc ≤ Real.log (cL / 2) := neg_abs_le _
    have hhl : hl * lb ≤ (L + 1) * lb := mul_le_mul_of_nonneg_right hh2 hlb0.le
    refine lt_min (lt_min (Real.exp_lt_exp.2 ?_) (Real.exp_lt_exp.2 ?_)) (Real.exp_lt_exp.2 ?_)
    · linarith
    · linarith
    · linarith
  have hgap' : ∀ (num : ℤ) (q' : ℕ), 1 ≤ q' → (q' : ℝ) ≤ R →
      γ / (q' : ℝ) ^ 0 ≤ |Q.coeff s - (num : ℝ) / (q' : ℝ)| := by
    intro num q' h1 h2
    rw [pow_zero, div_one, hcoef]
    exact hgap num q' h1 h2
  have hsum := hdy (X := X) (Y0 := Y0) (R := R) (γ := γ) 0 hY03 hY0X hR2 hRY0 hγ0 hRγ Q hdeg
    hgap' (Targets.mainSamplingWeight ps) 1 ⌊X⌋₊ (Nat.floor_le hXpos.le)
  -- normalization
  have hX2 : 2 ≤ X := by
    have : (3 : ℝ) ≤ X := hY03.trans hY0X
    linarith
  have hB := rgrid_baseline_lower ps hX2
  have hlogX0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hBpos : 0 < (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) :=
    lt_of_lt_of_le (by positivity) hB
  set S : ℝ := ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((Targets.mainSamplingWeight ps).value n : ℂ) *
    e (Q.eval (n : ℝ))‖ with hS
  have hnorm : ‖plawExpect ps X (fun n => e (Q.eval (n : ℝ)))‖ =
      S / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
    unfold plawExpect
    rw [norm_div, Complex.norm_natCast]
  rw [hnorm]
  set lX : ℝ := 1 + Real.log (2 * X) with hlX
  have hlog2X : Real.log (2 * X) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) hXpos.ne'
  have hlX1 : 1 ≤ lX := by rw [hlX, hlog2X]; linarith
  have hlXlog : Real.log X ≤ lX := by rw [hlX, hlog2X]; linarith
  have hinvB : 1 / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤ 6 * lX / (Real.log 2 * X) := by
    rw [div_le_div_iff₀ hBpos (by positivity)]
    have h1 : Real.log 2 / 6 * X / Real.log X * Real.log X = Real.log 2 / 6 * X := by
      field_simp
    have h2 : Real.log 2 * X ≤ 6 * Real.log X * (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
      have := mul_le_mul_of_nonneg_right hB hlogX0.le
      rw [h1] at this; linarith
    have h3 : 6 * Real.log X * (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤
        6 * lX * (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
      have := mul_le_mul_of_nonneg_right hlXlog hBpos.le
      linarith
    linarith
  -- the pieces of the bracket
  have hRc : R ^ (-cd) = Real.exp (-(cd * ρ)) := by
    rw [hRdef, ← Real.exp_mul]; ring_nf
  have hY0q : Y0 ^ (-1 / 4 : ℝ) = Real.exp (-((Real.log X - ρ) / 4)) := by
    rw [hY0e, ← Real.exp_mul]; ring_nf
  set E1 : ℝ := Real.exp (-(c' * ρ)) with hE1
  set E2 : ℝ := Real.exp (-(Real.log X / 8)) with hE2
  have hb1 : 1 / R ≤ E1 := by
    rw [hRdef, one_div, ← Real.exp_neg]
    have := mul_le_of_le_one_left hρ0 hc'1
    exact Real.exp_le_exp.2 (by linarith)
  have hb2 : 1 / X ≤ E2 := by
    rw [hXe, one_div, ← Real.exp_neg, hE2]
    exact Real.exp_le_exp.2 (by linarith)
  have hb3 : R ^ (-cd) ≤ E1 := by
    have := mul_le_mul_of_nonneg_right hc'd hρ0
    rw [hRc]; exact Real.exp_le_exp.2 (by linarith)
  have hb4 : Y0 ^ (-1 / 4 : ℝ) ≤ E2 := by
    rw [hY0q]; exact Real.exp_le_exp.2 (by linarith)
  have hE10 : 0 < E1 := Real.exp_pos _
  have hE20 : 0 < E2 := Real.exp_pos _
  -- `S / B ≤ C5 lX^{Ad+2}(E1 + E2)`
  have hY01 : (Y0 + 1) / X = 1 / R + 1 / X := by
    rw [hY0def]; field_simp
  have hSB : S / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤ C5 * lX ^ (Ad + 2) * (E1 + E2) := by
    have hS' : S ≤ (Y0 + 1) * lX + 2 * lX * (Kd * X * lX ^ Ad * (R ^ (-cd) + Y0 ^ (-1 / 4 : ℝ))) :=
      hsum
    have hS0 : 0 ≤ S := norm_nonneg _
    have step1 : S / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤ S * (6 * lX / (Real.log 2 * X)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinvB hS0
    refine step1.trans ?_
    have hpow2 : lX ^ 2 ≤ lX ^ (Ad + 2) := pow_le_pow_right₀ hlX1 (by omega)
    have hRcy : 0 ≤ R ^ (-cd) + Y0 ^ (-1 / 4 : ℝ) := by positivity
    have e1 : ((Y0 + 1) * lX + 2 * lX * (Kd * X * lX ^ Ad * (R ^ (-cd) + Y0 ^ (-1 / 4 : ℝ)))) *
        (6 * lX / (Real.log 2 * X)) =
        6 / Real.log 2 * (lX ^ 2 * ((Y0 + 1) / X) +
          2 * Kd * lX ^ (Ad + 2) * (R ^ (-cd) + Y0 ^ (-1 / 4 : ℝ))) := by
      field_simp
      ring
    calc S * (6 * lX / (Real.log 2 * X))
        ≤ ((Y0 + 1) * lX + 2 * lX * (Kd * X * lX ^ Ad * (R ^ (-cd) + Y0 ^ (-1 / 4 : ℝ)))) *
          (6 * lX / (Real.log 2 * X)) := mul_le_mul_of_nonneg_right hS' (by positivity)
      _ = 6 / Real.log 2 * (lX ^ 2 * ((Y0 + 1) / X) +
          2 * Kd * lX ^ (Ad + 2) * (R ^ (-cd) + Y0 ^ (-1 / 4 : ℝ))) := e1
      _ ≤ 6 / Real.log 2 * (lX ^ (Ad + 2) * (E1 + E2) +
          2 * Kd * lX ^ (Ad + 2) * (E1 + E2)) := by
          rw [hY01]
          have hp0 : 0 ≤ lX ^ (Ad + 2) := by positivity
          have hA1 : lX ^ 2 * (1 / R + 1 / X) ≤ lX ^ (Ad + 2) * (E1 + E2) :=
            mul_le_mul hpow2 (by linarith) (by positivity) hp0
          have hA2 : 2 * Kd * lX ^ (Ad + 2) * (R ^ (-cd) + Y0 ^ (-1 / 4 : ℝ)) ≤
              2 * Kd * lX ^ (Ad + 2) * (E1 + E2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have : 0 < 6 / Real.log 2 := by positivity
          exact mul_le_mul_of_nonneg_left (add_le_add hA1 hA2) this.le
      _ = C5 * lX ^ (Ad + 2) * (E1 + E2) := by rw [hC5]; ring
  -- absorbing the logarithms
  have hlXk : lX ≤ Real.exp (lk + t) := by
    have h1 : lX ≤ κ * L := by
      rw [hlX, hlog2X, hlogX', hκ]
      have h2 : L * lb / s ≤ L * lb := div_le_self (by positivity) hs0
      have h3 := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ 1 + Real.log 2)
      linarith
    have h2 : κ * L ≤ Real.exp (lk + t) := by
      rw [Real.exp_add, hLe]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc κ = Real.exp (Real.log κ) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp lk := Real.exp_le_exp.2 (le_abs_self _)
    linarith
  have hlXpow : lX ^ (Ad + 2) ≤ Real.exp (((Ad : ℝ) + 2) * (lk + t)) := by
    calc lX ^ (Ad + 2) ≤ Real.exp (lk + t) ^ (Ad + 2) := pow_le_pow_left₀ (by linarith) hlXk _
      _ = Real.exp (((Ad : ℝ) + 2) * (lk + t)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hfin1 : lX ^ (Ad + 2) * E1 ≤ Real.exp (-c₁ * W) := by
    calc lX ^ (Ad + 2) * E1 ≤ Real.exp (((Ad : ℝ) + 2) * (lk + t)) * E1 :=
          mul_le_mul_of_nonneg_right hlXpow hE10.le
      _ = Real.exp (((Ad : ℝ) + 2) * (lk + t) - c' * ρ) := by
          rw [hE1, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c₁ * W) := by
          refine Real.exp_le_exp.2 ?_
          have : c' * ρ = 2 * (c₁ * W) := by
            rw [hρ, hω, hc₁]; field_simp
          linarith
  have hfin2 : lX ^ (Ad + 2) * E2 ≤ Real.exp (-c₁ * W) := by
    calc lX ^ (Ad + 2) * E2 ≤ Real.exp (((Ad : ℝ) + 2) * (lk + t)) * E2 :=
          mul_le_mul_of_nonneg_right hlXpow hE20.le
      _ = Real.exp (((Ad : ℝ) + 2) * (lk + t) - Real.log X / 8) := by
          rw [hE2, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c₁ * W) := by
          refine Real.exp_le_exp.2 ?_
          have : Real.log X / 8 = L * lb / (8 * s) := by rw [hlogX']; field_simp
          linarith
  calc S / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤ C5 * lX ^ (Ad + 2) * (E1 + E2) := hSB
    _ = C5 * (lX ^ (Ad + 2) * E1 + lX ^ (Ad + 2) * E2) := by ring
    _ ≤ C5 * (Real.exp (-c₁ * W) + Real.exp (-c₁ * W)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfin1 hfin2) hC50.le
    _ = 2 * C5 * Real.exp (-c₁ * W) := by ring

/-- Paper: Section `cllt:pisot-inner`, (cllt:pinner) and (cllt:pinnerphase):
`PlltInnerPhaseStatement`. -/
theorem plltInnerPhase_holds : PlltInnerPhaseStatement := by
  intro β _ hP _hβZ
  exact ⟨rgrid_pinner hP, fun s hs A hA => rgrid_pinnerphase hP s hs A hA⟩

end GelfondSarnak.LocalLaws
