import GelfondSarnak.Effective.Interface

/-!
# Effective savings: first moments with rational constants

Paper: e:effective. The explicit product bounds `EffBase.Products` give the first moments and the
almost sure upper exponents on every base with the computable rational saving
`EffCert.momentSaving` and constant `EffCert.momentConst`. This file also contains the computable
rational data `effWord` of the word estimates, proved in `WordBound.lean`.

The only real quantity, the Perron value `θ`, is controlled by the integers of the certificate:
with `R = effLen σ B` (all entries of `M^B` are positive) every positive Perron column has all
ratios at most `R`, hence `θ^n / R ≤ |σ^n(i)| ≤ R θ^n`, and `θ ≤ effLen σ 1`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {d : ℕ}

/-! ### Computable rational outputs -/

/-- Paper: e:effective. The rational saving of the first moments. -/
def EffCert.momentSaving (c : EffCert d) : ℚ := min (c.rate / 2) (c.gamma / 2)

/-- Paper: e:effective. The rational constant of the first moments: half the Parseval constant
`d · effLen σ B` plus `3/2` times the product constant. -/
def EffCert.momentConst (σ : Substitution (Fin d)) (c : EffCert d) : ℚ :=
  (d : ℚ) * (effLen σ c.B : ℚ) / 2 + 3 * c.const σ / 2

/-- The total length of the output words of level `B`. -/
def effWdOut {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (B : ℕ) : ℕ :=
  ∑ k : Fin d, (outputWord σ π B k).length

/-- The length constant `D` of the levels of the word estimate. -/
def effWdD {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (c : EffCert d) : ℚ :=
  (effWdOut σ π c.B : ℚ) * (effLen σ c.B : ℚ) ^ 2 * (effLen σ 1 : ℚ) ^ 2

/-- The factor constant of the word recurrence. -/
def effWdM {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (c : EffCert d) : ℚ :=
  6 * ((effLen σ 1 : ℚ) * d * effWdOut σ π c.B + 2 * d * (effLen σ 1 : ℚ) ^ 2 +
    2 * (effLen σ 1 : ℚ) + effWdOut σ π c.B) + 10

/-- The pointwise constant of the word estimate, before the width. -/
def effWdN {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (c : EffCert d) : ℚ :=
  effWdM σ π c * max (c.const σ) 1 * (8 / c.gamma) ^ 2 * effWdD σ π c + 2

/-- The rational saving `δ` of the exceptional sets of the word estimate. -/
def effWdDelta (σ : Substitution (Fin d)) (c : EffCert d) : ℚ :=
  min (1 / 2) (c.rate / (effLen σ 1 : ℚ))

/-- The second-moment constant of the word estimate for the auxiliary saving `η`. -/
def effWdSecond {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (c : EffCert d)
    (η : ℚ) (l : ℕ) : ℚ :=
  (8 * ((d : ℚ) ^ 2 * (((b + 1) ^ l : ℕ) : ℚ) ^ 2) + 128 * (l : ℚ) ^ 2) * (8 / η) ^ 2 *
    (4 * effWdD σ π c) ^ 2

/-- Paper: e:effective. The rational data of the word estimates: `ε = γ / (4 Λ)`,
`δ = min (1/2) (rate / Λ)` with `Λ = effLen σ 1`, the product constant as exceptional constant,
the widths `N l`, and for orders `s ≤ s₀ < 2` the moment constants built from the second moment
with the auxiliary saving `(1 - s₀/2) δ / 2`. -/
def effWord {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (c : EffCert d) : EffWord where
  epsilon := c.gamma / (4 * (effLen σ 1 : ℚ))
  delta := effWdDelta σ c
  exceptional := c.const σ
  width := fun l => effWdN σ π c * l
  moment := fun s₀ l => (1 + effWdN σ π c * l) ^ 2 + c.const σ +
    effWdSecond σ π c ((1 - s₀ / 2) * effWdDelta σ c / 2) l

end GelfondSarnak.Spectral

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter
open scoped BigOperators Matrix

variable {d : ℕ}

/-! ### Integer control of the Perron value -/

theorem effMom_list_sum (L : List ℕ) (h : L.length = d) :
    (L.sum : ℝ) = ∑ i : Fin d, ((L.getD i 0 : ℕ) : ℝ) := by
  subst h
  rw [← Nat.cast_sum]
  congr 1
  conv_lhs => rw [← List.ofFn_getElem (xs := L)]
  rw [List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [List.getD_eq_getElem?_getD]

/-- `effLen σ n = Σ_i |σ^n(i)|`. -/
theorem effMom_effLen (σ : Substitution (Fin d)) (n : ℕ) :
    (effLen σ n : ℝ) = ∑ i : Fin d, ((iterateSubstitution σ n i).length : ℝ) := by
  unfold effLen
  rw [effMom_list_sum _ (certLengths_length σ n)]
  simp only [certLengths_getD]

theorem effMom_len_le_effLen (σ : Substitution (Fin d)) (n : ℕ) (i : Fin d) :
    ((iterateSubstitution σ n i).length : ℝ) ≤ effLen σ n := by
  rw [effMom_effLen]
  exact Finset.single_le_sum (f := fun i => ((iterateSubstitution σ n i).length : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)

theorem effMom_weight_le (u : Fin d → ℝ) (c : ℝ) (hc : ∀ a, u a ≤ c) (w : List (Fin d)) :
    (w.map u).sum ≤ (w.length : ℝ) * c := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]; push_cast
    linarith [hc a]

theorem effMom_le_weight (u : Fin d → ℝ) (c : ℝ) (hc : ∀ a, c ≤ u a) (w : List (Fin d)) :
    (w.length : ℝ) * c ≤ (w.map u).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]; push_cast
    linarith [hc a]

section Perron

variable {σ : Substitution (Fin d)} {θ : ℝ} {v : Fin d → ℝ}

/-- `θ^n ≤ effLen σ n` for a positive Perron column. -/
theorem effMom_pow_le_effLen (hv : ∀ i, 0 < v i)
    (heig : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v) (hd : 0 < d) (n : ℕ) :
    θ ^ n ≤ effLen σ n := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have h1 := effMom_weight_le v (v j₀) (fun a => hmax a (Finset.mem_univ a))
    (iterateSubstitution σ n j₀)
  rw [certWeight_iterate σ θ v heig] at h1
  have h2 : θ ^ n ≤ ((iterateSubstitution σ n j₀).length : ℝ) :=
    le_of_mul_le_mul_right h1 (hv j₀)
  exact h2.trans (effMom_len_le_effLen σ n j₀)

/-- The ratios of a positive Perron column are at most `effLen σ B`. -/
theorem effMom_ratio (hv : ∀ i, 0 < v i)
    (heig : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v) {B : ℕ}
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) (a b : Fin d) :
    v a ≤ (effLen σ B : ℝ) * v b := by
  have hd : 0 < d := a.pos
  have h1 : v a ≤ ((iterateSubstitution σ B b).map v).sum :=
    List.single_le_sum (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact (hv y).le) _ (List.mem_map_of_mem (hB b a))
  rw [certWeight_iterate σ θ v heig] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (effMom_pow_le_effLen hv heig hd B) (hv b).le)

theorem effMom_one_le_effLen {B : ℕ} (hB : ∀ c i, i ∈ iterateSubstitution σ B c) (hd : 0 < d) :
    (1 : ℝ) ≤ effLen σ B := by
  have h := effMom_len_le_effLen σ B ⟨0, hd⟩
  have h1 : 1 ≤ (iterateSubstitution σ B ⟨0, hd⟩).length :=
    List.length_pos_of_mem (hB ⟨0, hd⟩ ⟨0, hd⟩)
  have h2 : (1 : ℝ) ≤ ((iterateSubstitution σ B ⟨0, hd⟩).length : ℝ) := by exact_mod_cast h1
  linarith

/-- Paper: e:effective. `|σ^n(i)| ≤ R θ^n` with `R = effLen σ B`. -/
theorem effMom_len_le (hv : ∀ i, 0 < v i)
    (heig : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v) {B : ℕ}
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) (n : ℕ) (i : Fin d) :
    ((iterateSubstitution σ n i).length : ℝ) ≤ (effLen σ B : ℝ) * θ ^ n := by
  have hR : (1 : ℝ) ≤ effLen σ B := effMom_one_le_effLen hB i.pos
  have h1 := effMom_le_weight v (v i / effLen σ B) (fun a => by
    rw [div_le_iff₀ (by linarith), mul_comm]; exact effMom_ratio hv heig hB i a)
    (iterateSubstitution σ n i)
  rw [certWeight_iterate σ θ v heig] at h1
  have hvi := hv i
  have h2 : ((iterateSubstitution σ n i).length : ℝ) * v i ≤ (effLen σ B : ℝ) * θ ^ n * v i := by
    have : ((iterateSubstitution σ n i).length : ℝ) * (v i / effLen σ B) * effLen σ B =
        ((iterateSubstitution σ n i).length : ℝ) * v i := by field_simp
    rw [← this]
    calc _ ≤ θ ^ n * v i * effLen σ B := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h2 hvi

/-- Paper: e:effective. `θ^n ≤ R |σ^n(i)|` with `R = effLen σ B`. -/
theorem effMom_pow_le (hv : ∀ i, 0 < v i)
    (heig : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v) {B : ℕ}
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) (n : ℕ) (i : Fin d) :
    θ ^ n ≤ (effLen σ B : ℝ) * ((iterateSubstitution σ n i).length : ℝ) := by
  have h1 := effMom_weight_le v ((effLen σ B : ℝ) * v i) (fun a => effMom_ratio hv heig hB a i)
    (iterateSubstitution σ n i)
  rw [certWeight_iterate σ θ v heig] at h1
  have h2 : θ ^ n * v i ≤ (effLen σ B : ℝ) * ((iterateSubstitution σ n i).length : ℝ) * v i := by
    calc _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_right h2 (hv i)

end Perron

/-- The content of the auxiliary check. -/
theorem effMom_aux {σ : Substitution (Fin d)} {B : ℕ} (h : effAux σ B = true) :
    0 < d ∧ 1 ≤ B ∧ (∀ c i, i ∈ iterateSubstitution σ B c) ∧
      ∀ c, 2 ≤ (iterateSubstitution σ B c).length := by
  unfold effAux at h
  exact of_decide_eq_true h

/-! ### First moments -/

/-- Paper: e:effective (moment step of e:torus-amplification and e:line). `momAbstract` with the
explicit constant `C₀/2 + C/2 + C` and every saving `ε ≤ min (c/2) (log θ / 2 - ω)`. -/
theorem effMom_abstract {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (θ : ℝ) (hθ : 1 < θ) (f g : ℕ → X → ℝ)
    (hfint : ∀ n, Integrable (f n) μ) (hf2int : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (h2 : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ C₀ * θ ^ n)
    (hg : ∀ n x, g n x ≤ f n x)
    (C c ω ε : ℝ) (hC : 0 < C) (hc : 0 < c) (hε1 : ε ≤ c / 2) (hε2 : ε ≤ Real.log θ / 2 - ω)
    (hE : ∀ n : ℕ, 1 ≤ n → ∃ E : Set X, MeasurableSet E ∧
      μ E ≤ ENNReal.ofReal (C * Real.exp (-c * n)) ∧
      ∀ x ∉ E, f n x ≤ C * Real.exp (ω * n)) :
    (∀ n : ℕ, 1 ≤ n → (∫ x, f n x ∂μ) ≤
        (C₀ / 2 + C / 2 + C) * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
      (∀ᵐ x ∂μ, ExpGrowth.expGrowthSup (fun n => ENNReal.ofReal (g n x)) ≤
        ((Real.log θ / 2 - ε : ℝ) : EReal)) := by
  have hθ0 : 0 < θ := by linarith
  choose E hEm hEμ hEb using hE
  refine ⟨?_, ?_⟩
  · intro n hn
    set a := θ ^ ((n : ℝ) / 2) with ha
    set q := Real.exp (-(c / 2) * n) with hq
    have ha0 : 0 < a := Real.rpow_pos_of_pos hθ0 _
    have hq0 : 0 < q := Real.exp_pos _
    have hsq : θ ^ n = a ^ 2 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul_natCast hθ0.le]
      congr 1; ring
    have hqsq : Real.exp (-c * n) = q ^ 2 := by
      rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have haexp : a = Real.exp (Real.log θ / 2 * n) := by
      rw [ha, Real.rpow_def_of_pos hθ0]; congr 1; ring
    set s := q / a with hs
    have hs0 : 0 < s := div_pos hq0 ha0
    set B := C * Real.exp (ω * n)
    have hB0 : 0 ≤ B := by positivity
    have hpt := momPointwise (E n hn) (f n) s B hs0 hB0 (hEb n hn)
    have hind : Integrable ((E n hn).indicator (1 : X → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hEm n hn)
    have hint : Integrable (fun x => s / 2 * f n x ^ 2 + 1 / (2 * s) * (E n hn).indicator 1 x + B)
        μ := (((hf2int n).const_mul _).add (hind.const_mul _)).add (integrable_const _)
    have hmono := integral_mono (hfint n) hint hpt
    have hI : (∫ x, s / 2 * f n x ^ 2 + 1 / (2 * s) * (E n hn).indicator 1 x + B ∂μ) =
        s / 2 * (∫ x, f n x ^ 2 ∂μ) + 1 / (2 * s) * μ.real (E n hn) + B := by
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_indicator_one (hEm n hn), integral_const]
      · simp only [probReal_univ, smul_eq_mul, one_mul]
      · exact (hf2int n).const_mul _
      · exact hind.const_mul _
      · exact ((hf2int n).const_mul _).add (hind.const_mul _)
      · exact integrable_const _
    rw [hI] at hmono
    have hEr : μ.real (E n hn) ≤ C * q ^ 2 := by
      rw [← hqsq]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hEμ n hn)
    have hfirst : s / 2 * ∫ x, f n x ^ 2 ∂μ ≤ C₀ / 2 * (a * q) := by
      have := h2 n
      rw [hsq] at this
      calc s / 2 * ∫ x, f n x ^ 2 ∂μ ≤ s / 2 * (C₀ * a ^ 2) := by gcongr
        _ = C₀ / 2 * (a * q) := by rw [hs]; field_simp
    have hsecond : 1 / (2 * s) * μ.real (E n hn) ≤ C / 2 * (a * q) := by
      calc 1 / (2 * s) * μ.real (E n hn) ≤ 1 / (2 * s) * (C * q ^ 2) := by gcongr
        _ = C / 2 * (a * q) := by rw [hs]; field_simp
    have hqε : q ≤ Real.exp (-ε * n) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [hq]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hBε : B ≤ C * (a * Real.exp (-ε * n)) := by
      have : Real.exp (ω * n) ≤ a * Real.exp (-ε * n) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [haexp, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left this hC.le
    have haq : a * q ≤ a * Real.exp (-ε * n) := mul_le_mul_of_nonneg_left hqε ha0.le
    have h3 : C₀ / 2 * (a * q) ≤ C₀ / 2 * (a * Real.exp (-ε * n)) :=
      mul_le_mul_of_nonneg_left haq (by positivity)
    have h4 : C / 2 * (a * q) ≤ C / 2 * (a * Real.exp (-ε * n)) :=
      mul_le_mul_of_nonneg_left haq (by positivity)
    calc (∫ x, f n x ∂μ) ≤ _ := hmono
      _ ≤ C₀ / 2 * (a * Real.exp (-ε * n)) + C / 2 * (a * Real.exp (-ε * n)) +
          C * (a * Real.exp (-ε * n)) := by linarith
      _ = (C₀ / 2 + C / 2 + C) * a * Real.exp (-ε * n) := by ring
  · set F : ℕ → Set X := fun n => if h : 1 ≤ n then E n h else ∅ with hF
    have hFμ : ∀ n, μ (F n) ≤ ENNReal.ofReal (C * Real.exp (-c * n)) := by
      intro n
      by_cases h : 1 ≤ n
      · simp only [F, h, ↓reduceDIte]; exact hEμ n h
      · simp only [F, h, ↓reduceDIte, measure_empty]; exact bot_le
    have hsum : Summable (fun n : ℕ => C * Real.exp (-c * n)) := by
      have : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine (this.mul_left C).congr fun n => ?_
      rw [← Real.exp_nat_mul]; congr 2; ring
    have htsum : ∑' n, μ (F n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hFμ)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with x hx
    have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (g n x) ≤
        ENNReal.ofReal C * EReal.exp ((ω : EReal) * n) := by
      filter_upwards [hx, eventually_ge_atTop 1] with n hn h1
      have hn' : x ∉ E n h1 := by simpa [F, h1] using hn
      have := (hg n x).trans (hEb n h1 x hn')
      have hc : ((ω : EReal) * (n : EReal)) = ((ω * n : ℝ) : EReal) := by
        rw [EReal.coe_mul]; rfl
      rw [hc, EReal.exp_coe, ← ENNReal.ofReal_mul hC.le]
      exact ENNReal.ofReal_le_ofReal this
    calc _ ≤ ExpGrowth.expGrowthSup (fun n : ℕ => EReal.exp ((ω : EReal) * n)) :=
          ExpGrowth.expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hev
      _ = ω := ExpGrowth.expGrowthSup_exp
      _ ≤ _ := EReal.coe_le_coe_iff.mpr (by linarith)

/-- The products of a base bound the full products with the exponent `log θ / 2 - γ / 2`. -/
theorem effMom_full {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {pt : X → Fin d → FrequencyCircle} {σ : Substitution (Fin d)} {θ C c γ : ℝ}
    (h : EffProducts μ pt σ θ C c γ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ E : Set X, MeasurableSet E ∧ μ E ≤ ENNReal.ofReal (C * Real.exp (-c * n)) ∧
      ∀ x ∉ E, frobeniusNorm (additiveFourierProduct σ n (pt x)) ≤
        C * Real.exp ((Real.log θ / 2 - γ / 2) * n) := by
  obtain ⟨-, -, -, -, hK⟩ := h
  obtain ⟨E, hEm, hEμ, hEb⟩ := hK n hn
  refine ⟨E, hEm, hEμ, fun x hx => ?_⟩
  have h1 := hEb x hx 0 n (by omega)
  simp only [Function.iterate_zero, id] at h1
  calc _ ≤ _ := h1
    _ = C * Real.exp ((Real.log θ / 2 - γ / 2) * n) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

set_option linter.unusedVariables false in
/-- Paper: e:effective. First moments and almost sure upper exponents on every base, with the
computable rational constant `c.momentConst σ` and saving `c.momentSaving`. -/
theorem effMoment_sound (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (base : EffBase d) (hbase : base.Positive) (c : EffCert d)
    (hB : effAux σ c.B = true) (h : base.Products σ θ (c.const σ) c.rate c.gamma) :
    base.MomentBound σ θ (c.momentConst σ) c.momentSaving := by
  obtain ⟨hd, -, hBmem, -⟩ := effMom_aux hB
  obtain ⟨hθ1, v, hv, heig⟩ := hθ
  have hθ0 : 0 < θ := by linarith
  -- the Parseval constant
  set C₀ : ℝ := (d : ℝ) * (effLen σ c.B : ℝ) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hpars : ∀ n, (∑ i : Fin d, ((iterateSubstitution σ n i).length : ℝ)) ≤ C₀ * θ ^ n :=
    fun n => by
      calc _ ≤ ∑ _i : Fin d, (effLen σ c.B : ℝ) * θ ^ n :=
            Finset.sum_le_sum fun i _ => effMom_len_le hv heig hBmem n i
        _ = C₀ * θ ^ n := by simp [hC₀]; ring
  have hconst : ((c.momentConst σ : ℚ) : ℝ) = C₀ / 2 + (c.const σ : ℝ) / 2 + (c.const σ : ℝ) := by
    simp only [EffCert.momentConst, hC₀]; push_cast; ring
  have hsav : ((c.momentSaving : ℚ) : ℝ) = min ((c.rate : ℝ) / 2) ((c.gamma : ℝ) / 2) := by
    simp only [EffCert.momentSaving]; push_cast; rfl
  cases base with
  | torus =>
    have hP : EffProducts (letterTorusHaar d) id σ θ (c.const σ) c.rate c.gamma := h
    obtain ⟨hC, hc, hγ, -, -⟩ := hP
    have hint : ∀ n, Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z))
        (letterTorusHaar d) := fun n =>
      (momContinuous_norm σ n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : ∀ n, Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z) ^ 2)
        (letterTorusHaar d) := fun n =>
      ((momContinuous_norm σ n).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    obtain ⟨hmom, hae⟩ := effMom_abstract (letterTorusHaar d) θ hθ1
      (fun n z => frobeniusNorm (additiveFourierProduct σ n z))
      (fun n z => euclideanOperatorNorm (additiveFourierProduct σ n z)) hint hint2 C₀ hC₀0
      (fun n => by rw [integral_additiveFourierProduct_frobenius_sq]; exact hpars n)
      (fun n z => momOp_le_frobenius _) (c.const σ) c.rate (Real.log θ / 2 - c.gamma / 2)
      (c.momentSaving) hC hc (by rw [hsav]; exact min_le_left _ _)
      (by rw [hsav]; linarith [min_le_right ((c.rate : ℝ) / 2) ((c.gamma : ℝ) / 2)])
      (fun n hn => effMom_full h n hn)
    refine ⟨?_, ?_, fun n hn => ⟨hint n, ?_⟩, hae⟩
    · rw [hconst]; positivity
    · rw [hsav]; exact lt_min (by linarith) (by linarith)
    · rw [hconst]; exact hmom n hn
  | line u =>
    have hu : ∀ i, 0 < u i := hbase
    have hP : EffProducts circleHaar (fun (t : FrequencyCircle) i => u i • t) σ θ (c.const σ)
        c.rate c.gamma := h
    obtain ⟨hC, hc, hγ, -, -⟩ := hP
    have hint : ∀ n, Integrable (fun t : FrequencyCircle =>
        frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t))) circleHaar := fun n =>
      (momContinuous_line σ n u).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : ∀ n, Integrable (fun t : FrequencyCircle =>
        frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t)) ^ 2) circleHaar := fun n =>
      ((momContinuous_line σ n u).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    obtain ⟨hmom, hae⟩ := effMom_abstract circleHaar θ hθ1
      (fun n t => frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t)))
      (fun n t => euclideanOperatorNorm (additiveFourierProduct σ n (fun i => u i • t)))
      hint hint2 C₀ hC₀0
      (fun n => by rw [integral_additiveFourierProduct_line_frobenius_sq σ n u hu]; exact hpars n)
      (fun n t => momOp_le_frobenius _) (c.const σ) c.rate (Real.log θ / 2 - c.gamma / 2)
      (c.momentSaving) hC hc (by rw [hsav]; exact min_le_left _ _)
      (by rw [hsav]; linarith [min_le_right ((c.rate : ℝ) / 2) ((c.gamma : ℝ) / 2)])
      (fun n hn => effMom_full h n hn)
    refine ⟨?_, ?_, fun n hn => ⟨hint n, ?_⟩, hae⟩
    · rw [hconst]; positivity
    · rw [hsav]; exact lt_min (by linarith) (by linarith)
    · rw [hconst]; exact hmom n hn

end GelfondSarnak.Spectral
