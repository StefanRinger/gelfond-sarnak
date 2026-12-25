import GelfondSarnak.AutomaticOrbits.NormalNecessaryCore
import GelfondSarnak.Automata.ArithmeticTestCylinders
import GelfondSarnak.Transfer.PolynomialWordCount

/-!
# Scales, high cylinders and the biased starts

Paper: proof of `b:automatic-normality`, necessity: "Fix its low word, residue, length class
and high cylinder, and write `F(x) ∼ A x^β` with `A > 0`, `β > 1`. Put `X = (q^W/A)^{1/β}` along
the specified length class. Choose fixed `0 < u < v < 1` whose `β`th powers lie strictly inside
the high cylinder. For each fixed word length `l` and sufficiently large `W`, all
`⌊F(n+j)⌋`, `0 ≤ j < l`, have that high word when `uX ≤ n ≤ vX`."

Main result: `normal_biased_of_positions`. It reduces `NormalBiasedStarts` for a required test
law to `NormalPositionsStatement`: on the windows `[uX, vX]` (integers, or primes) a positive
proportion of the starts has a residue word modulo `R = D q^L` from the family of real-polynomial
residue words (`Transfer.polynomialResidueWordFinset`, at most polynomially many, by
`Transfer.polynomialResidueWordFinset_card_le`), and hits the tested residue at least `l/T`
times. The constraint `v ≤ 3u/2` keeps the windows inside dyadic ranges.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.Targets
open scoped BigOperators

/-! ## The asymptotics of the inputs and the windows -/

/-- Paper: proof of `b:automatic-normality`: `F(x) ∼ A x^β` with `A > 0`, `β > 1`. -/
theorem normal_input_asymptotic (input : AdmissibleInput) :
    ∃ A β : ℝ, 0 < A ∧ 1 < β ∧
      Tendsto (fun x : ℝ => input.eval x / x ^ β) atTop (𝓝 A) := by
  cases input with
  | polynomial P hdeg hlc =>
      refine ⟨P.leadingCoeff, P.natDegree, hlc, by exact_mod_cast hdeg, ?_⟩
      have hP : P ≠ 0 := fun h => by simp [h] at hdeg
      have hd : P.degree = (Polynomial.X ^ P.natDegree : Polynomial ℝ).degree := by
        rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP]
      have h := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq P
        (Polynomial.X ^ P.natDegree) hd
      simp only [Polynomial.leadingCoeff_X_pow, div_one, Polynomial.eval_pow,
        Polynomial.eval_X] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [AdmissibleInput.eval, Real.rpow_natCast]
  | power scale c hscale hc hnot =>
      refine ⟨scale, c, hscale, hc, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [AdmissibleInput.eval]
      have : 0 < x ^ c := Real.rpow_pos_of_pos hx c
      rw [Real.rpow_eq_pow, mul_div_assoc, div_self this.ne', mul_one]

/-- Paper: proof of `b:automatic-normality`: for `0 ≤ α < α'` there are `0 < u < v ≤ 3u/2`
such that, for each `l` and large `X`, `α A X^β ≤ F(x) < α' A X^β` on `[uX, vX + l]`. -/
theorem normal_window (input : AdmissibleInput) {A β : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hlim : Tendsto (fun x : ℝ => input.eval x / x ^ β) atTop (𝓝 A))
    {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α < α') :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v ≤ 3 / 2 * u ∧ ∀ l : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ x : ℝ, u * X ≤ x → x ≤ v * X + l →
        α * (A * X ^ β) ≤ input.eval x ∧ input.eval x < α' * (A * X ^ β) := by
  set ρ₁ := (2 * α + α') / 3 with hρ₁
  set ρ₂ := (α + 2 * α') / 3 with hρ₂
  have hρ₁pos : 0 < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁₂ : ρ₁ < ρ₂ := by rw [hρ₁, hρ₂]; linarith
  have hρ₂α' : ρ₂ < α' := by rw [hρ₂]; linarith
  have hαρ₁ : α < ρ₁ := by rw [hρ₁]; linarith
  set u := ρ₁ ^ β⁻¹ with hu
  have hupos : 0 < u := Real.rpow_pos_of_pos hρ₁pos _
  have huβ : u ^ β = ρ₁ := by
    rw [hu, ← Real.rpow_mul hρ₁pos.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hρ₂u : u < ρ₂ ^ β⁻¹ := by
    rw [hu]
    exact Real.rpow_lt_rpow hρ₁pos.le hρ₁₂ (inv_pos.mpr hβ)
  set v := min (ρ₂ ^ β⁻¹) (3 / 2 * u) with hv
  have huv : u < v := lt_min hρ₂u (by linarith)
  have hvpos : 0 < v := hupos.trans huv
  have hvβ : v ^ β ≤ ρ₂ := by
    calc v ^ β ≤ (ρ₂ ^ β⁻¹) ^ β :=
          Real.rpow_le_rpow hvpos.le (min_le_left _ _) hβ.le
      _ = ρ₂ := by
          rw [← Real.rpow_mul (hρ₁pos.trans hρ₁₂).le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  -- the upper perturbation
  have hcont : ContinuousAt (fun θ : ℝ => (1 + θ) * (v + θ) ^ β) 0 := by
    apply ContinuousAt.mul (continuousAt_const.add continuousAt_id)
    exact (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by simp; linarith))
  have hval : (fun θ : ℝ => (1 + θ) * (v + θ) ^ β) 0 < α' := by
    simp only [add_zero, one_mul]; linarith
  obtain ⟨θ₀, hθ₀, hθ₀ball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_lt
    continuousAt_const hval)
  set θ := min (θ₀ / 2) (min ((ρ₁ - α) / ρ₁) (1 / 2)) with hθ
  have hθpos : 0 < θ := lt_min (by linarith) (lt_min (div_pos (by linarith) hρ₁pos) (by norm_num))
  have hθup : (1 + θ) * (v + θ) ^ β < α' := by
    have h := hθ₀ball (y := θ) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    simpa using h
  have hθlow : α ≤ (1 - θ) * ρ₁ := by
    have : θ ≤ (ρ₁ - α) / ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hρ₁pos] at this
    nlinarith
  refine ⟨u, v, hupos, huv, min_le_right _ _, fun l => ?_⟩
  -- eventually the ratio is within `θ A`
  have hnear : ∀ᶠ x : ℝ in atTop, |input.eval x / x ^ β - A| < θ * A := by
    have := hlim.eventually (Metric.ball_mem_nhds A (by positivity : 0 < θ * A))
    filter_upwards [this] with x hx
    rwa [Real.dist_eq] at hx
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hnear.and (eventually_gt_atTop (0 : ℝ)))
  filter_upwards [eventually_ge_atTop (x₁ / u), eventually_ge_atTop ((l : ℝ) / θ),
    eventually_gt_atTop (0 : ℝ)] with X hX1 hXl hXpos
  intro x hx hx'
  have hux : x₁ ≤ x := by
    have : x₁ ≤ u * X := by rw [div_le_iff₀ hupos] at hX1; linarith
    linarith
  obtain ⟨hratio, hxpos⟩ := hx₁ x hux
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hxpos β
  have hXβ : 0 < X ^ β := Real.rpow_pos_of_pos hXpos β
  have hF : input.eval x = (input.eval x / x ^ β) * x ^ β := by field_simp
  rw [abs_lt] at hratio
  have hlowx : ρ₁ * X ^ β ≤ x ^ β := by
    rw [← huβ, ← Real.mul_rpow hupos.le hXpos.le]
    exact Real.rpow_le_rpow (by positivity) hx hβ.le
  have hupx : x ^ β ≤ (v + θ) ^ β * X ^ β := by
    rw [← Real.mul_rpow (by positivity) hXpos.le]
    apply Real.rpow_le_rpow hxpos.le _ hβ.le
    have : (l : ℝ) ≤ θ * X := by rw [div_le_iff₀ hθpos] at hXl; linarith
    nlinarith
  constructor
  · rw [hF]
    calc α * (A * X ^ β) ≤ (1 - θ) * ρ₁ * (A * X ^ β) :=
          mul_le_mul_of_nonneg_right hθlow (by positivity)
      _ = ((1 - θ) * A) * (ρ₁ * X ^ β) := by ring
      _ ≤ (input.eval x / x ^ β) * x ^ β := by
          have hθ1 : θ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have hr : (1 - θ) * A ≤ input.eval x / x ^ β := by linarith [hratio.1]
          have hr0 : 0 ≤ (1 - θ) * A := mul_nonneg (by linarith) hA.le
          exact mul_le_mul hr hlowx (by positivity) (hr0.trans hr)
  · rw [hF]
    calc (input.eval x / x ^ β) * x ^ β ≤ ((1 + θ) * A) * ((v + θ) ^ β * X ^ β) := by
          have hr : input.eval x / x ^ β ≤ (1 + θ) * A := by linarith [hratio.2]
          exact mul_le_mul hr hupx hxβ.le (by positivity)
      _ = ((1 + θ) * (v + θ) ^ β) * (A * X ^ β) := by ring
      _ < α' * (A * X ^ β) := mul_lt_mul_of_pos_right hθup (by positivity)

/-- The floor of a real point of the high cylinder `[h q^{W-k}, (h+1) q^{W-k})`. -/
theorem normal_floor_cylinder {q : ℕ} (hq : 1 ≤ q) {W k hv : ℕ} (hk : k ≤ W) (hhv : hv < q ^ k)
    {y : ℝ} (h1 : (hv : ℝ) / (q : ℝ) ^ k * (q : ℝ) ^ W ≤ y)
    (h2 : y < ((hv : ℝ) + 1) / (q : ℝ) ^ k * (q : ℝ) ^ W) :
    0 ≤ Int.floor y ∧ (Int.floor y).toNat < q ^ W ∧
      (Int.floor y).toNat / q ^ (W - k) = hv := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsplit : (q : ℝ) ^ W = (q : ℝ) ^ k * (q : ℝ) ^ (W - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hqpos k
  have hlowR : ((hv * q ^ (W - k) : ℕ) : ℝ) ≤ y := by
    push_cast
    calc (hv : ℝ) * (q : ℝ) ^ (W - k) = (hv : ℝ) / (q : ℝ) ^ k * (q : ℝ) ^ W := by
          rw [hsplit]; field_simp
      _ ≤ y := h1
  have hupR : y < (((hv + 1) * q ^ (W - k) : ℕ) : ℝ) := by
    push_cast
    calc y < ((hv : ℝ) + 1) / (q : ℝ) ^ k * (q : ℝ) ^ W := h2
      _ = ((hv : ℝ) + 1) * (q : ℝ) ^ (W - k) := by rw [hsplit]; field_simp
  have hfl1 : ((hv * q ^ (W - k) : ℕ) : ℤ) ≤ Int.floor y := by
    apply Int.le_floor.mpr; exact_mod_cast hlowR
  have hfl2 : Int.floor y < (((hv + 1) * q ^ (W - k) : ℕ) : ℤ) := by
    apply Int.floor_lt.mpr; exact_mod_cast hupR
  have hnonneg : 0 ≤ Int.floor y := le_trans (by positivity) hfl1
  refine ⟨hnonneg, ?_, ?_⟩
  · have h := hfl2
    rw [← Int.toNat_of_nonneg hnonneg] at h
    have h' : (Int.floor y).toNat < (hv + 1) * q ^ (W - k) := by exact_mod_cast h
    calc (Int.floor y).toNat < (hv + 1) * q ^ (W - k) := h'
      _ ≤ q ^ k * q ^ (W - k) := Nat.mul_le_mul_right _ hhv
      _ = q ^ W := by rw [← pow_add, Nat.add_sub_cancel' hk]
  · have hlo : hv * q ^ (W - k) ≤ (Int.floor y).toNat := by
      have := hfl1
      rw [← Int.toNat_of_nonneg hnonneg] at this
      exact_mod_cast this
    have hhi : (Int.floor y).toNat < (hv + 1) * q ^ (W - k) := by
      have := hfl2
      rw [← Int.toNat_of_nonneg hnonneg] at this
      exact_mod_cast this
    have hqW : 0 < q ^ (W - k) := pow_pos (by omega) _
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hqW).mpr hhi)
    · exact (Nat.le_div_iff_mul_le hqW).mpr hlo

/-! ## Residue words and hit sets -/

/-- The residue word of the floors `⌊F(n + j)⌋ mod R`, `j < l`. -/
def normalResidueWord (input : AdmissibleInput) (R l n : ℕ) : Fin l → ZMod R :=
  fun j => ((Int.floor (input.eval ((n + j.val : ℕ) : ℝ)) : ℤ) : ZMod R)

/-- The positions `j < l` where the residue word takes the value `c`. -/
def normalHitSet {R l : ℕ} (word : Fin l → ZMod R) (c : ZMod R) : Finset (Fin l) :=
  Finset.univ.filter fun j => word j = c

/-- The scale base: `X` for integer starts and `X / log X` for prime starts. -/
def normalScaleBase (X : ℝ) (b : Bool) : ℝ := if b then X / Real.log X else X

/-- Paper: proof of `b:automatic-normality`, necessity: "For every sufficiently large fixed `l`,
a positive proportion `γ` of all starts lies in the selected interval and satisfies
`|I(n)| ≥ l/(2bR)`. … There are only `l^{O(1)}` possible sets `I(n)`." On the windows
`[uX, vX]`, a proportion `γ` of the starts (primes if `b`) has a real-polynomial residue word of
degree `≤ d` modulo `R` and at least `l/T` hits of the residue `c`. -/
def NormalPositionsStatement (input : AdmissibleInput) (R : ℕ) [NeZero R] (c : ZMod R)
    (u v : ℝ) (b : Bool) : Prop :=
  ∃ (γ T : ℝ) (d l₀ : ℕ), 0 < γ ∧ 0 < T ∧ ∀ l : ℕ, l₀ ≤ l → ∀ᶠ X : ℝ in atTop,
    γ * normalScaleBase X b ≤
      ((((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n => (b = true → Nat.Prime n) ∧
        normalResidueWord input R l n ∈ Transfer.polynomialResidueWordFinset R d l ∧
          (l : ℝ) ≤ T * ((normalHitSet (normalResidueWord input R l n) c).card : ℝ)).card :
            ℕ) : ℝ)

/-! ## From positions to biased starts -/

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The modulus `R = D q^L` of a test. -/
def normalTestModulus (hq : 2 ≤ q) (low : List (Fin q)) : ℕ :=
  F.incrementOrder hq * q ^ low.length

theorem normalTestModulus_pos (hq : 2 ≤ q) (low : List (Fin q)) :
    0 < normalTestModulus F hq low :=
  Nat.mul_pos (F.incrementOrder_pos hq) (pow_pos (by omega) _)

/-- The tested residue `d + q^L t`. -/
def normalTestResidue (low : List (Fin q)) (valueClass : ℕ) : ℕ :=
  lsdWordValue low + q ^ low.length * valueClass

/-- The upper bound for prime counts used for the scale comparison. -/
theorem normal_primeCount_le_scale {v : ℝ} (hv : 0 < v) :
    ∀ᶠ X : ℝ in atTop, ((primeCount ⌊v * X⌋₊ : ℕ) : ℝ) ≤
      (4 * v * (2 * Real.log 4 + 2)) * (X / Real.log X) := by
  filter_upwards [eventually_ge_atTop (4 / v), eventually_ge_atTop (v ^ 2),
    eventually_ge_atTop ((2 / v) ^ 2), eventually_ge_atTop (3 : ℝ)] with X hX hXv hXv' hX3
  set N := ⌊v * X⌋₊ with hN
  have hvX : 4 ≤ v * X := by rw [div_le_iff₀ hv] at hX; linarith
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) < v * X := by linarith
    exact Nat.le_floor (by exact_mod_cast this.le)
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNle : (N : ℝ) ≤ v * X := Nat.floor_le (by linarith)
  have hNge : v * X - 1 ≤ N := by have := Nat.lt_floor_add_one (v * X); rw [← hN] at this; linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hupper := Arithmetic.primeCount_upper N hN3
  -- `log N ≥ log X / 4`
  have hNsq : Real.sqrt X ≤ N := by
    have h1 : Real.sqrt X ≤ v * X / 2 := by
      have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
      have hsXpos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
      have hvs : 2 / v ≤ Real.sqrt X := by
        rw [Real.le_sqrt (by positivity) (by linarith)]; exact hXv'
      have : 2 ≤ v * Real.sqrt X := by
        have := mul_le_mul_of_nonneg_left hvs hv.le
        rwa [mul_div_cancel₀ _ hv.ne'] at this
      nlinarith
    linarith
  have hlogNX : Real.log X / 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hNsq
    rw [Real.log_sqrt (by linarith)] at h
    exact h
  calc ((primeCount N : ℕ) : ℝ) ≤ (2 * Real.log 4 + 2) * (N : ℝ) / Real.log (N : ℝ) := hupper
    _ ≤ (2 * Real.log 4 + 2) * (v * X) / (Real.log X / 2) := by
        have hc : 0 < 2 * Real.log 4 + 2 := by
          have : 0 < Real.log 4 := Real.log_pos (by norm_num); positivity
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNle hc.le)
          (by positivity) hlogNX
    _ ≤ (4 * v * (2 * Real.log 4 + 2)) * (X / Real.log X) := by
        rw [div_div_eq_mul_div]
        have hc : 0 < 2 * Real.log 4 + 2 := by
          have : 0 < Real.log 4 := Real.log_pos (by norm_num); positivity
        rw [div_le_iff₀ hlogX]
        field_simp
        nlinarith [hc, hv, hlogX]

/-- Paper: proof of `b:automatic-normality`, necessity: the positions statement on the windows
of a required test gives biased starts for its law. -/
theorem normal_biased_of_positions (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s)
    (input : AdmissibleInput) (b : Bool) (low : List (Fin q)) (hlowne : low ≠ [])
    (hlow : M.MinimalImage (M.image Finset.univ low)) (target : ResetFrame.Image (M := M))
    (lengthClass valueClass : ℕ)
    (hpos : ∀ u v : ℝ, 0 < u → u < v → v ≤ 3 / 2 * u →
      have : NeZero (normalTestModulus F hq low) := ⟨(normalTestModulus_pos F hq low).ne'⟩
      NormalPositionsStatement input (normalTestModulus F hq low)
        ((normalTestResidue low valueClass : ℕ) : ZMod (normalTestModulus F hq low)) u v b) :
    NormalBiasedStarts F hq output input b
      (F.arithmeticTestLaw hq output low hlow target lengthClass valueClass) := by
  set R := normalTestModulus F hq low with hR
  have hRpos : 0 < R := normalTestModulus_pos F hq low
  have : NeZero R := ⟨hRpos.ne'⟩
  have hL : 1 ≤ low.length := List.length_pos_iff.mpr hlowne
  have hR2 : 2 ≤ R := by
    have h1 := F.incrementOrder_pos hq
    have h2 : q ≤ q ^ low.length := Nat.le_self_pow (by omega) q
    calc 2 ≤ q := hq
      _ ≤ q ^ low.length := h2
      _ ≤ R := Nat.le_mul_of_pos_left _ h1
  set c : ZMod R := ((normalTestResidue low valueClass : ℕ) : ZMod R) with hc
  -- the high word
  obtain ⟨high, hhigh⟩ := target.property.1
  set k := high.length with hk
  set hv := lsdWordValue high with hhv
  have hhvlt : hv < q ^ k := lsdWordValue_lt hq high
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by linarith) k
  set α := (hv : ℝ) / (q : ℝ) ^ k with hα
  set α' := ((hv : ℝ) + 1) / (q : ℝ) ^ k with hα'
  have hα0 : 0 ≤ α := by positivity
  have hαα' : α < α' := div_lt_div_of_pos_right (by linarith) hqk
  obtain ⟨A₀, β, hA₀, hβ, hlim⟩ := normal_input_asymptotic input
  obtain ⟨u, v, hu, huv, hv32, hwindow⟩ := normal_window input hA₀ (by linarith) hlim hα0 hαα'
  obtain ⟨γ, T, d, l₀, hγ, hT, hposl⟩ := hpos u v hu huv hv32
  -- constants
  have hvpos : 0 < v := hu.trans huv
  set Cπ := 4 * v * (2 * Real.log 4 + 2) with hCπdef
  have hCπ : 0 < Cπ := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [hCπdef]; positivity
  have hvC : 0 < v + Cπ := by linarith
  set γ' := γ / (v + Cπ) with hγ'
  have hγ'pos : 0 < γ' := div_pos hγ hvC
  refine ⟨γ', T, (7 * R : ℝ) ^ (d + 1), (d + 1) * (d + 1), max l₀ 1, hγ'pos, hT, ?_⟩
  intro l hl
  have hl₀ : l₀ ≤ l := le_of_max_le_left hl
  have hl1 : 1 ≤ l := le_of_max_le_right hl
  set 𝓘 : Finset (Finset (Fin l)) :=
    ((Transfer.polynomialResidueWordFinset R d l).image fun w => normalHitSet w c).filter
      fun I => (l : ℝ) ≤ T * (I.card : ℝ) with h𝓘
  refine ⟨𝓘, ?_, ?_, ?_⟩
  · -- few sets
    have h1 : 𝓘.card ≤ (Transfer.polynomialResidueWordFinset R d l).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have h2 := (Transfer.polynomialResidueWordFinset_card_le R d l hR2 hl1).trans
      (Transfer.polynomialWord_paper_bound_le_monomial R d l)
    have h3 : (𝓘.card : ℝ) ≤ ((7 * R) ^ (d + 1) * (l + 1) ^ ((d + 1) * (d + 1)) : ℕ) := by
      exact_mod_cast h1.trans h2
    simpa using h3
  · intro I hI
    exact (Finset.mem_filter.mp hI).2
  · -- the scales
    set D₀ := F.zeroOrder hq with hD₀
    have hD₀pos : 0 < D₀ := F.zeroOrder_pos hq
    set Wseq : ℕ → ℕ := fun i => low.length + lengthClass + D₀ * (k + i) with hWseq
    set Xseq : ℕ → ℝ := fun i => ((q : ℝ) ^ Wseq i / A₀) ^ β⁻¹ with hXseq
    have hXβ : ∀ i, A₀ * Xseq i ^ β = (q : ℝ) ^ Wseq i := by
      intro i
      simp only [hXseq]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one]
      field_simp
    have hXtend : Tendsto Xseq atTop atTop := by
      have hW : Tendsto Wseq atTop atTop := by
        apply tendsto_atTop_mono (fun i => (by simp only [hWseq]; nlinarith : i ≤ Wseq i))
        exact tendsto_id
      have hqW : Tendsto (fun i => (q : ℝ) ^ Wseq i) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hqR).comp hW
      have h := (tendsto_rpow_atTop (inv_pos.mpr (by linarith : (0 : ℝ) < β))).comp
        (hqW.atTop_div_const hA₀)
      exact h
    have hNtend : Tendsto (fun i => ⌊v * Xseq i⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hXtend.const_mul_atTop (hu.trans huv))
    -- the eventual properties along the scales
    have hev : ∀ᶠ i : ℕ in atTop,
        (γ * normalScaleBase (Xseq i) b ≤
          ((((Finset.Icc ⌈u * Xseq i⌉₊ ⌊v * Xseq i⌋₊).filter fun n =>
            (b = true → Nat.Prime n) ∧
            normalResidueWord input R l n ∈ Transfer.polynomialResidueWordFinset R d l ∧
              (l : ℝ) ≤ T * ((normalHitSet (normalResidueWord input R l n) c).card : ℝ)).card :
                ℕ) : ℝ)) ∧
        (∀ x : ℝ, u * Xseq i ≤ x → x ≤ v * Xseq i + l →
          α * (A₀ * Xseq i ^ β) ≤ input.eval x ∧ input.eval x < α' * (A₀ * Xseq i ^ β)) ∧
        1 ≤ u * Xseq i ∧
        ((primeCount ⌊v * Xseq i⌋₊ : ℕ) : ℝ) ≤ Cπ * (Xseq i / Real.log (Xseq i)) ∧
        3 ≤ Xseq i := by
      have h1 := hXtend.eventually (hposl l hl₀)
      have h2 := hXtend.eventually (hwindow l)
      have h3 := hXtend.eventually (eventually_ge_atTop (1 / u))
      have h4 := hXtend.eventually (normal_primeCount_le_scale (hu.trans huv))
      have h5 := hXtend.eventually (eventually_ge_atTop (3 : ℝ))
      filter_upwards [h1, h2, h3, h4, h5] with i hi1 hi2 hi3 hi4 hi5
      refine ⟨hi1, hi2, ?_, hi4, hi5⟩
      rw [div_le_iff₀ hu] at hi3; linarith
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨i, hiN, hi⟩ := ((hNtend.eventually (eventually_ge_atTop N₀)).and hev).exists
    obtain ⟨hcount, hwin, hu1, hprime, hX3⟩ := hi
    refine ⟨⌊v * Xseq i⌋₊, hiN, ?_⟩
    set X := Xseq i
    set N := ⌊v * X⌋₊
    have hXpos : 0 < X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    -- the base comparison
    have hbase : γ' * (mainBaseline N b : ℝ) ≤ γ * normalScaleBase X b := by
      have hγ'le : γ' * (v + Cπ) = γ := by rw [hγ']; exact div_mul_cancel₀ _ hvC.ne'
      cases b
      · simp only [mainBaseline, Bool.false_eq_true, ite_false, normalScaleBase]
        have hN : (N : ℝ) ≤ v * X := Nat.floor_le (mul_nonneg hvpos.le hXpos.le)
        calc γ' * (N : ℝ) ≤ γ' * (v * X) := mul_le_mul_of_nonneg_left hN hγ'pos.le
          _ ≤ γ' * ((v + Cπ) * X) := by
              apply mul_le_mul_of_nonneg_left _ hγ'pos.le; nlinarith
          _ = γ * X := by rw [← hγ'le]; ring
      · simp only [mainBaseline, ite_true, normalScaleBase]
        calc γ' * ((primeCount N : ℕ) : ℝ) ≤ γ' * (Cπ * (X / Real.log X)) :=
              mul_le_mul_of_nonneg_left hprime hγ'pos.le
          _ ≤ γ' * ((v + Cπ) * (X / Real.log X)) := by
              apply mul_le_mul_of_nonneg_left _ hγ'pos.le
              have : 0 ≤ X / Real.log X := div_nonneg hXpos.le hlogX.le
              nlinarith
          _ = γ * (X / Real.log X) := by rw [← hγ'le]; ring
    refine hbase.trans (hcount.trans ?_)
    -- every counted start is a biased start
    have hsub : ((Finset.Icc ⌈u * X⌉₊ N).filter fun n =>
        (b = true → Nat.Prime n) ∧
        normalResidueWord input R l n ∈ Transfer.polynomialResidueWordFinset R d l ∧
          (l : ℝ) ≤ T * ((normalHitSet (normalResidueWord input R l n) c).card : ℝ)) ⊆
        (Finset.Icc 1 N).filter fun n => (b = true → Nat.Prime n) ∧
          automaticWordDefined input l n ∧
            ∃ I ∈ 𝓘, NormalLawOn F hq output input
              (F.arithmeticTestLaw hq output low hlow target lengthClass valueClass) I n := by
      intro n hn
      obtain ⟨hnI, hprimen, hword, hsize⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnI
      have hnlow : u * X ≤ n := (Nat.ceil_le.mp hn1)
      have hnhigh : (n : ℝ) ≤ v * X :=
        (Nat.le_floor_iff (mul_nonneg hvpos.le hXpos.le)).mp hn2
      have hn1' : 1 ≤ n := by
        have : (1 : ℝ) ≤ n := le_trans hu1 hnlow
        exact_mod_cast this
      -- each position lies in the cylinder
      have hcyl : ∀ j : Fin l, 0 ≤ Int.floor (input.eval ((n + j.val : ℕ) : ℝ)) ∧
          (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat < q ^ Wseq i ∧
          (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat / q ^ (Wseq i - k) = hv := by
        intro j
        have hx1 : u * X ≤ ((n + j.val : ℕ) : ℝ) := by push_cast; linarith [j.val.cast_nonneg (α := ℝ)]
        have hx2 : ((n + j.val : ℕ) : ℝ) ≤ v * X + l := by
          push_cast
          have : (j.val : ℝ) ≤ l := by exact_mod_cast j.isLt.le
          linarith
        obtain ⟨hw1, hw2⟩ := hwin _ hx1 hx2
        rw [hXβ i] at hw1 hw2
        have hkW : k ≤ Wseq i := by
          simp only [hWseq]; nlinarith
        exact normal_floor_cylinder (by omega) hkW hhvlt hw1 hw2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1', hn2⟩, hprimen,
        fun j => (hcyl j).1, normalHitSet (normalResidueWord input R l n) c, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hword, rfl⟩, hsize⟩
      · intro j hj
        have hjc : normalResidueWord input R l n j = c := (Finset.mem_filter.mp hj).2
        obtain ⟨hnn, hlt, hhighv⟩ := hcyl j
        unfold normalPositionLaw
        apply F.naturalLaw_eq_arithmeticTest_of_cylinder hq output hzero low hlow target high
          hhigh lengthClass valueClass (Wseq i)
        · simp only [hWseq, ← hk]; nlinarith
        · exact hlt
        · have h := hjc
          simp only [normalResidueWord, hc, normalTestResidue] at h
          rw [← Int.toNat_of_nonneg hnn] at h
          push_cast at h ⊢
          exact h
        · simp only [hWseq]
          have : low.length + lengthClass + D₀ * (k + i) - low.length =
              lengthClass + D₀ * (k + i) := by omega
          rw [this]
          exact Nat.add_mul_mod_self_left lengthClass D₀ (k + i)
        · exact hhighv
    exact_mod_cast Finset.card_le_card hsub

end GelfondSarnak.AutomaticOrbits
