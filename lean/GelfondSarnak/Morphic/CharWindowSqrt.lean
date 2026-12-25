import GelfondSarnak.Morphic.CharWindowProof
import GelfondSarnak.Morphic.ZeroFreqSqrt

/-!
# The second assertion of Lemma d:short-projected on the windows, rate `(log H)^{−1/2}`

The squared rate is `K/(log H)^{1/2}`. The windows need only that the rate tends to zero: the proof
picks one large `H`.

* `ShortHeightGoodSqrt`, `CharWindowHeightSqrt`;
* `charWindowHeightSqrt_of : ZeroFreqHeightSqrt → CharWindowHeightSqrt`;
* `windowShortHeight_of_sqrt : CharWindowHeightSqrt → … → WindowShortHeight`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

section Windows

open MeasureTheory Filter Topology
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped ComplexConjugate NNReal

/-- The short means of `F` along the windows are within `K/(log H)^{1/2}` of admissible height
functions, for every `H ≥ 2` (`ShortHeightGood` with the rate `(log H)^{−1/2}`). -/
def ShortHeightGoodSqrt (N : ℕ → ℕ) (W : ℕ → Finset ℕ) (t : ℕ → ℝ) (F : ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ H : ℕ, 2 ≤ H → ∀ η : ℝ, 0 < η → ∃ φ : ℝ → ℂ, AdmissibleHeight φ ∧
    ∀ᶠ j in atTop, heightDev (N j) (W j) (t j) F H φ ≤ K / Real.sqrt (Real.log H) + η

/-- Paper, Lemma d:short-projected, second assertion, on the windows, with the rate
`(log H)^{−1/2}`. -/
def CharWindowHeightSqrt : Prop :=
  ∀ (N lo hi : ℕ → ℕ) (u : ℕ → ℂ) (t : ℕ → ℝ), Tendsto N atTop atTop → (∀ j, 1 ≤ lo j) →
    (∀ j, hi j ≤ N j) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * N j ≤ (Finset.Icc (lo j) (hi j)).card) →
    (∀ n, ‖u n‖ ≤ 1) → CoprimeMultiplicative u → u 1 = 1 →
    Tendsto (fun j => t j / N j) atTop (𝓝 0) → UniqueTwist N (fun j => aArr u (t j)) →
    ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ) (f : ℕ → ℂ), 1 ≤ M → IsCharLike f → (∀ n, 1 ≤ n → f (n + M) = f n) →
        ShortHeightGoodSqrt (fun j => N (ψ (ψ' j)))
          (fun j => Finset.Icc (lo (ψ (ψ' j))) (hi (ψ (ψ' j)))) (fun j => t (ψ (ψ' j)))
          (fun n => f n * u n) C

/-- Finite linear combinations (the proof of `ShortHeightGood.sum`). -/
theorem ShortHeightGoodSqrt.sum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (F : ℕ → ℂ)
    (G : ι → ℕ → ℂ) {N : ℕ → ℕ} {W : ℕ → Finset ℕ} {t : ℕ → ℝ} (hW : ∀ j, ∀ n ∈ W j, 1 ≤ n)
    (hF : ∀ n, 1 ≤ n → F n = ∑ i ∈ s, w i * G i n) (K : ι → ℝ)
    (hG : ∀ i ∈ s, ShortHeightGoodSqrt N W t (G i) (K i)) :
    ShortHeightGoodSqrt N W t F ((∑ i ∈ s, ‖w i‖) * ∑ i ∈ s, ‖w i‖ * K i) := by
  classical
  intro H hH η hη
  set S := ∑ i ∈ s, ‖w i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  set η' := η / (S ^ 2 + 1) with hη'
  have hη'0 : 0 < η' := div_pos hη (by positivity)
  have hch : ∀ i ∈ s, ∃ φ : ℝ → ℂ, AdmissibleHeight φ ∧
      ∀ᶠ j in atTop, heightDev (N j) (W j) (t j) (G i) H φ ≤ K i / Real.sqrt (Real.log H) + η' :=
    fun i hi => hG i hi H hH η' hη'0
  choose! φ hφ hev using hch
  refine ⟨fun x => ∑ i ∈ s, w i * φ i x, admissibleHeight_sum s w φ hφ, ?_⟩
  filter_upwards [(Filter.eventually_all_finset s).mpr hev] with j hj
  refine (heightDev_sum_le s w F G φ (hW j) hF (t j) H).trans ?_
  have e : ∑ i ∈ s, ‖w i‖ * (K i / Real.sqrt (Real.log H) + η') =
      (∑ i ∈ s, ‖w i‖ * K i) / Real.sqrt (Real.log H) + S * η' := by
    rw [Finset.sum_div, hS, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSη : S * (S * η') ≤ η := by
    rw [← mul_assoc, ← sq, hη', mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc S * ∑ i ∈ s, ‖w i‖ * heightDev (N j) (W j) (t j) (G i) H (φ i)
      ≤ S * ∑ i ∈ s, ‖w i‖ * (K i / Real.sqrt (Real.log H) + η') := by
        gcongr with i hi
        exact hj i hi
    _ = S * (∑ i ∈ s, ‖w i‖ * K i) / Real.sqrt (Real.log H) + S * (S * η') := by
        rw [e, mul_add, mul_div_assoc]
    _ ≤ S * (∑ i ∈ s, ‖w i‖ * K i) / Real.sqrt (Real.log H) + η := by linarith

/-- `WindowShortHeight` from `CharWindowHeightSqrt` (`H` is chosen so that `K/(log H)^{1/2} ≤ ε²/16`). -/
theorem windowShortHeight_of_sqrt (hC : CharWindowHeightSqrt) (hres : ResidueIndicatorComponentsStatement) :
    WindowShortHeight := by
  intro P D hD g hgb hmult hg1 d base hst hpt hwt σ t hdata m hm k ε hε ψ hψ
  obtain ⟨hσ, ht0, hUT⟩ := hdata
  have hgbm : CoprimeMultiplicative (fun n => conj (g n)) := by
    have h := hst.weight_mult 0
    have e : d.weight 0 = fun n => conj (g n) := funext (hwt 0)
    rwa [e] at h
  obtain ⟨Cg, hCg⟩ := hgb
  have hgbC : ∀ n, ‖(fun n => conj (g n)) n‖ ≤ Cg := fun n => by
    show ‖conj (g n)‖ ≤ Cg
    rw [Complex.norm_conj]; exact hCg n
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, u = reducedWeight (fun n => conj (g n)) := ⟨_, rfl⟩
  have hu1 : ∀ n, ‖u n‖ ≤ 1 := by rw [hu]; exact norm_reducedWeight_le_one hgbm hgbC
  have humult : CoprimeMultiplicative u := by rw [hu]; exact coprimeMultiplicative_reducedWeight hgbm
  have hu11 : u 1 = 1 := by
    have h := reducedWeight_mul_prod (fun n => conj (g n)) (n := 1) one_pos
    rw [Nat.primeFactors_one, Finset.prod_empty, Complex.ofReal_one, mul_one] at h
    rw [hu, h]
    show conj (g 1) = 1
    rw [hg1, map_one]
  rw [← hu] at hUT
  obtain ⟨c, hc, hwin⟩ := hst.window_large
  obtain ⟨ψ', hψ', C, hC0, hgood⟩ := hC (fun j => d.N (σ j)) (fun j => d.lo (σ j))
    (fun j => d.hi (σ j)) u t (hst.tendsto_N.comp hσ.tendsto_atTop) (fun j => hst.one_le_lo _)
    (fun j => hst.hi_le_N _) ⟨c, hc, hσ.tendsto_atTop.eventually hwin⟩ hu1 humult hu11 ht0 hUT
    ψ hψ
  have hW : ∀ j, ∀ n ∈ Finset.Icc (d.lo (σ (ψ (ψ' j)))) (d.hi (σ (ψ (ψ' j)))), 1 ≤ n :=
    fun j n hn => (hst.one_le_lo _).trans (Finset.mem_Icc.mp hn).1
  -- the truncation level
  set Cm := max Cg 1 with hCm
  have hCm1 : 1 ≤ Cm := le_max_right _ _
  obtain ⟨R, hR⟩ := exists_nat_gt (16 * Cm ^ 3 / (c * ε ^ 2))
  have hRpos : (0 : ℝ) < R := lt_trans (by positivity) hR
  have hR1 : 1 ≤ R := by
    have : 0 < R := by exact_mod_cast hRpos
    omega
  -- the periodic multiplier and the error
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, ∀ n, b n = conj (rootQ m ^ k) ^ n := ⟨_, fun n => rfl⟩
  have hb1 : ∀ n, ‖b n‖ ≤ 1 := fun n => by
    rw [hb, norm_pow, Complex.norm_conj, norm_pow, norm_rootQ, one_pow, one_pow]
  obtain ⟨cap, hcap⟩ : ∃ cap : ℕ → ℝ, ∀ n, cap n = capMultiplier (fun n => conj (g n)) R n :=
    ⟨_, fun n => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℂ, ∀ n, e n = conj (g n) - u n * (cap n : ℂ) := ⟨_, fun n => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = m * R.factorial := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero R))
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : ℕ → ℂ, ∀ n, f₀ n = b n * (cap n : ℂ) := ⟨_, fun n => rfl⟩
  have hf₀mod : ∀ n, f₀ (n % M) = f₀ n := by
    intro n
    rw [hf₀, hf₀, hb, hb, hcap, hcap,
      conj_pow_mod (rootQ_pow_pow_eq_one hm k) (by rw [hM]; exact dvd_mul_right m _) n,
      capMultiplier_mod _ (fun p hp hpR => ?_) n]
    rw [hM]
    exact (Nat.dvd_factorial hp.pos hpR).trans (dvd_mul_left _ _)
  -- residue expansion
  have hind : ∀ r < M, ∀ n, 1 ≤ n → (if n % M = r then (1 : ℂ) else 0) =
      ∑ x ∈ compIdx M r, compCoef M r x *
        dilationComponent (r.gcd M) (naturalCharacter x.1) x.2 n := by
    intro r hr n hn
    have h := hres M r n (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hr] at h
    rw [h, compIdx, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    simp only [compCoef]
    ring
  have hf₀exp : ∀ n, 1 ≤ n → f₀ n * u n =
      ∑ r ∈ Finset.range M, f₀ r * ((if n % M = r then (1 : ℂ) else 0) * u n) := by
    intro n _
    have e1 : ∑ r ∈ Finset.range M, f₀ r * ((if n % M = r then (1 : ℂ) else 0) * u n) =
        ∑ r ∈ Finset.range M, (if n % M = r then f₀ r * u n else 0) :=
      Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [e1, Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.mod_lt n (by omega : 0 < M), ↓reduceIte]
    rw [hf₀mod]
  have hgoodr : ∀ r ∈ Finset.range M, ShortHeightGoodSqrt (fun j => d.N (σ (ψ (ψ' j))))
      (fun j => Finset.Icc (d.lo (σ (ψ (ψ' j)))) (d.hi (σ (ψ (ψ' j))))) (fun j => t (ψ (ψ' j)))
      (fun n => (if n % M = r then (1 : ℂ) else 0) * u n)
      ((∑ x ∈ compIdx M r, ‖compCoef M r x‖) * ∑ x ∈ compIdx M r, ‖compCoef M r x‖ * C) := by
    intro r hr
    refine ShortHeightGoodSqrt.sum (compIdx M r) (compCoef M r) _
      (fun x n => dilationComponent (r.gcd M) (naturalCharacter x.1) x.2 n * u n) hW ?_
      (fun _ => C) ?_
    · intro n hn
      rw [hind r (Finset.mem_range.mp hr) n hn, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    · intro x _
      obtain ⟨h1, h2⟩ := compFun_props hM1 r x
      exact hgood M _ hM1 h1 h2
  obtain ⟨KF, hgoodF⟩ : ∃ KF : ℝ, ShortHeightGoodSqrt (fun j => d.N (σ (ψ (ψ' j))))
      (fun j => Finset.Icc (d.lo (σ (ψ (ψ' j)))) (d.hi (σ (ψ (ψ' j))))) (fun j => t (ψ (ψ' j)))
      (fun n => f₀ n * u n) KF :=
    ⟨_, ShortHeightGoodSqrt.sum (Finset.range M) f₀ (fun n => f₀ n * u n)
      (fun r n => (if n % M = r then (1 : ℂ) else 0) * u n) hW hf₀exp _ hgoodr⟩
  -- the length of the short means
  obtain ⟨H0, hH0⟩ := exists_nat_gt (Real.exp ((16 * max KF 0 / ε ^ 2) ^ 2))
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = H0 + 2 := ⟨_, rfl⟩
  have hH2 : 2 ≤ H := by omega
  have hL : 0 < Real.sqrt (Real.log H) :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < H)))
  have hKH : KF / Real.sqrt (Real.log H) ≤ ε ^ 2 / 16 := by
    have hlog : 16 * max KF 0 / ε ^ 2 ≤ Real.sqrt (Real.log H) := by
      rw [Real.le_sqrt (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H)))]
      rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < H))]
      refine hH0.le.trans ?_
      exact_mod_cast (by omega : H0 ≤ H)
    rw [div_le_iff₀ (by positivity)] at hlog
    rw [div_le_iff₀ hL]
    have : KF ≤ max KF 0 := le_max_left _ _
    nlinarith
  obtain ⟨φ, hφ, hφev⟩ := hgoodF H hH2 (ε ^ 2 / 16) (by positivity)
  refine ⟨ψ', hψ', H, by omega, φ, hφ, ?_⟩
  have hτ : StrictMono (fun j => σ (ψ (ψ' j))) := hσ.comp (hψ.comp hψ')
  filter_upwards [hφev, hτ.tendsto_atTop.eventually hwin,
    (hst.tendsto_N.comp hτ.tendsto_atTop).eventually (eventually_ge_atTop (H + 1))]
    with j hj hcj hNH
  have hNH' : H + 1 ≤ d.N (σ (ψ (ψ' j))) := hNH
  have hcj' : c * (d.N (σ (ψ (ψ' j))) : ℝ) ≤ (d.window (σ (ψ (ψ' j)))).card := hcj
  have hj' : heightDev (d.N (σ (ψ (ψ' j))))
      (Finset.Icc (d.lo (σ (ψ (ψ' j)))) (d.hi (σ (ψ (ψ' j))))) (t (ψ (ψ' j)))
      (fun n => f₀ n * u n) H φ ≤ KF / Real.sqrt (Real.log H) + ε ^ 2 / 16 := hj
  have hWsub : d.window (σ (ψ (ψ' j))) ⊆ Finset.Icc 1 (d.N (σ (ψ (ψ' j)))) := fun n hn => by
    have h := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨(hst.one_le_lo _).trans h.1, h.2.trans (hst.hi_le_N _)⟩
  set Nj := d.N (σ (ψ (ψ' j))) with hNj
  set Wj := d.window (σ (ψ (ψ' j))) with hWj
  set tj := t (ψ (ψ' j)) with htj
  have hNpos : (0 : ℝ) < Nj := by exact_mod_cast (by omega : 0 < Nj)
  have hcard : (0 : ℝ) < Wj.card := lt_of_lt_of_le (by positivity) hcj'
  set X : ℕ → ℂ := fun n => (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, f₀ (n + h) * u (n + h) -
    Complex.exp (((tj * Real.log n : ℝ) : ℂ) * Complex.I) * φ ((n : ℝ) / Nj) with hX
  set E : ℕ → ℂ := fun n => (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, b (n + h) * e (n + h) with hE
  have hdec : ∀ n, (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, conj (rootQ m ^ k) ^ (n + h) *
      conj (g (n + h)) - Complex.exp (((tj * Real.log n : ℝ) : ℂ) * Complex.I) *
        φ ((n : ℝ) / Nj) = X n + E n := by
    intro n
    have e1 : ∀ h, conj (rootQ m ^ k) ^ (n + h) * conj (g (n + h)) =
        f₀ (n + h) * u (n + h) + b (n + h) * e (n + h) := by
      intro h; rw [hf₀, he, hb]; ring
    simp only [hX, hE, e1, Finset.sum_add_distrib]
    ring
  have hXdev : (Wj.card : ℝ)⁻¹ * ∑ n ∈ Wj, ‖X n‖ ^ 2 ≤ ε ^ 2 / 8 := by
    have h : (Wj.card : ℝ)⁻¹ * ∑ n ∈ Wj, ‖X n‖ ^ 2 = heightDev Nj
        (Finset.Icc (d.lo (σ (ψ (ψ' j)))) (d.hi (σ (ψ (ψ' j))))) tj (fun n => f₀ n * u n) H φ :=
      rfl
    rw [h]
    linarith
  have heB : ∀ x, ‖e x‖ ≤ 2 * Cm := by
    intro x
    rw [he]
    have hcx : cap x ≤ Cm := by rw [hcap, hCm]; exact capMultiplier_le hgbm hgbC R x
    have hcx0 : 0 < cap x := by rw [hcap]; exact capMultiplier_pos _ R x
    calc ‖conj (g x) - u x * (cap x : ℂ)‖ ≤ ‖conj (g x)‖ + ‖u x‖ * cap x := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcx0]
      _ ≤ Cg + 1 * Cm := by
          gcongr
          · rw [Complex.norm_conj]; exact hCg x
          · exact hu1 x
      _ ≤ 2 * Cm := by have := le_max_left Cg 1; linarith
  have heA : ∀ X : ℕ, ∑ x ∈ Finset.Icc 1 X, ‖e x‖ ≤ (Cm * Cm / R) * X := by
    intro X
    have h := sum_norm_sub_capMultiplier_le hgbm hgbC hR1 X
    rw [← hCm] at h
    have e2 : ∀ x ∈ Finset.Icc 1 X, ‖e x‖ = ‖(fun n => conj (g n)) x -
        reducedWeight (fun n => conj (g n)) x * (capMultiplier (fun n => conj (g n)) R x : ℂ)‖ := by
      intro x _; rw [he, hcap, hu]
    rw [Finset.sum_congr rfl e2]
    refine h.trans ?_
    have h1 : Cm * (Cm - 1) ≤ Cm * Cm := by nlinarith
    calc Cm * (Cm - 1) * ((X : ℝ) / R) ≤ Cm * Cm * ((X : ℝ) / R) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Cm * Cm / R * X := by ring
  have hEsum : ∑ n ∈ Wj, ‖E n‖ ^ 2 ≤ 2 * Cm * (Cm * Cm / R * ((Nj : ℝ) + H)) :=
    sum_norm_sq_shortMean_le (by linarith) heB hb1 heA hWsub (by omega)
  have hEdev : (Wj.card : ℝ)⁻¹ * ∑ n ∈ Wj, ‖E n‖ ^ 2 ≤ ε ^ 2 / 4 := by
    rw [inv_mul_le_iff₀ hcard]
    have hR' : 16 * Cm ^ 3 < R * (c * ε ^ 2) := by
      rw [div_lt_iff₀ (by positivity)] at hR; linarith
    have hHN : (H : ℝ) ≤ Nj := by exact_mod_cast (by omega : H ≤ Nj)
    calc ∑ n ∈ Wj, ‖E n‖ ^ 2 ≤ 2 * Cm * (Cm * Cm / R * ((Nj : ℝ) + H)) := hEsum
      _ ≤ 2 * Cm * (Cm * Cm / R * (2 * Nj)) := by gcongr; linarith
      _ = (4 * Cm ^ 3 / R) * Nj := by ring
      _ ≤ (c * ε ^ 2 / 4) * Nj := by
          refine mul_le_mul_of_nonneg_right ?_ hNpos.le
          rw [div_le_iff₀ hRpos]
          have : c * ε ^ 2 / 4 * R = R * (c * ε ^ 2) / 4 := by ring
          linarith
      _ = (c * Nj) * (ε ^ 2 / 4) := by ring
      _ ≤ Wj.card * (ε ^ 2 / 4) := by gcongr
  calc _ = (Wj.card : ℝ)⁻¹ * ∑ n ∈ Wj, ‖X n + E n‖ ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun n _ => by rw [hdec n]
    _ ≤ (Wj.card : ℝ)⁻¹ * ∑ n ∈ Wj, (2 * ‖X n‖ ^ 2 + 2 * ‖E n‖ ^ 2) := by
        gcongr with n _
        have := norm_add_le (X n) (E n)
        nlinarith [norm_nonneg (X n), norm_nonneg (E n), norm_nonneg (X n + E n),
          sq_nonneg (‖X n‖ - ‖E n‖)]
    _ = 2 * ((Wj.card : ℝ)⁻¹ * ∑ n ∈ Wj, ‖X n‖ ^ 2) +
          2 * ((Wj.card : ℝ)⁻¹ * ∑ n ∈ Wj, ‖E n‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ ε ^ 2 := by have := sq_nonneg ε; linarith

end Windows

section Model

open MeasureTheory Filter Topology Real
open scoped ComplexConjugate NNReal BoundedContinuousFunction

/-- The model bound with the rate `(log H)^{−1/2}`. -/
theorem model_height_bound_sqrt (hZ : ZeroFreqHeightSqrt) {N : ℕ → ℕ} {u : ℕ → ℂ} {t : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hN1 : ∀ j, 1 ≤ N j) (hu1 : ∀ n, ‖u n‖ ≤ 1)
    (humult : CoprimeMultiplicative u) (hu11 : u 1 = 1)
    (ht0 : Tendsto (fun j => t j / N j) atTop (𝓝 0)) (hUT : UniqueTwist N (fun j => aArr u (t j)))
    {a : ℕ → ℂ} (ha : ∀ n, Tendsto (fun j => aArr u (t j) n) atTop (𝓝 (a n)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {ξ : Measure ModelPt}
    (hξ : IsPointLimit (fun j => N (ψ j))
      (modelPoint (fun j => N (ψ j)) (fun _ => u) (fun j => t (ψ j))) ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (f : ℕ → ℂ), 1 ≤ M → IsCharLike f →
      (∀ n, 1 ≤ n → f (n + M) = f n) → ∀ H : ℕ, 2 ≤ H → ∃ φ : ℝ → ℂ, AdmissibleHeight φ ∧
        ∫ ω, ‖zfAvg H M ∅ 0 f modelA ω - φ ω.1‖ ^ 2 ∂ξ ≤ C / Real.sqrt (Real.log H) := by
  have := hξ.1
  have hNψ : Tendsto (fun j => N (ψ j)) atTop atTop := hN.comp hψ.tendsto_atTop
  have hfl : (fun j => ⌊(1 : ℝ) * (N (ψ j) : ℝ)⌋₊) = fun j => N (ψ j) :=
    funext fun j => by rw [one_mul, Nat.floor_natCast]
  have hξfl : IsPointLimit (fun j => ⌊(1 : ℝ) * (N (ψ j) : ℝ)⌋₊)
      (modelPoint (fun j => N (ψ j)) (fun j => (fun _ => u) (ψ j)) (fun j => t (ψ j))) ξ := by
    rw [hfl]; exact hξ
  have hS : MeasurePreserving modelShift ξ ξ :=
    IsPointLimit.measurePreserving_modelShift (N := fun j => N (ψ j)) (u := fun _ => u) hNψ
      (fun j => hN1 _) (fun _ n => hu1 n) one_pos hξfl
      (fun j => by rw [one_mul, Nat.floor_natCast]; exact hN1 _)
  by_cases hsum : Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ))
  · obtain ⟨C, hC, hZ'⟩ := hZ N (fun _ => u) t 0 hN hN1 (fun _ n => hu1 n) (fun _ => humult)
      (fun _ => hu11) ht0 hUT a ha hsum
    refine ⟨C, hC, fun M f hM hf hper H hH => ?_⟩
    obtain ⟨φ, hreg, -, hint⟩ := hZ' ψ hψ 1 one_pos ξ hξfl hS ∅ (fun p hp => absurd hp
      (Finset.notMem_empty p)) 0 M f hM hf hper H hH
    exact ⟨φ, hreg, hint⟩
  · have hA0 : ∀ᵐ ω ∂ξ, modelA ω = 0 :=
      ae_modelA_eq_zero_of_not_summable (M := fun j => N (ψ j)) hNψ hξ (fun _ n => hu1 n)
        (fun _ => humult) (fun n => (ha n).comp hψ.tendsto_atTop) hsum
    have hall : ∀ᵐ ω ∂ξ, ∀ k : ℕ, modelA (modelShift^[k] ω) = 0 :=
      ae_all_iff.mpr fun k => (hS.iterate k).quasiMeasurePreserving.tendsto_ae.eventually hA0
    refine ⟨1, one_pos, fun M f hM hf hper H hH => ⟨fun _ => 0, regular_zero, ?_⟩⟩
    have hL : 0 < Real.sqrt (Real.log H) :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < H)))
    have h0 : (fun ω => ‖zfAvg H M ∅ 0 f modelA ω - (fun _ : ℝ => (0 : ℂ)) ω.1‖ ^ 2) =ᵐ[ξ]
        fun _ => (0 : ℝ) := by
      filter_upwards [hall] with ω hω
      simp only [zfAvg, shortAvg, hω, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero]
      norm_num
    rw [integral_congr_ae h0, integral_zero]
    positivity

set_option maxHeartbeats 800000 in
/-- Paper, Lemma d:short-projected, second assertion, on the windows with the twist restored,
with the rate `(log H)^{−1/2}`. -/
theorem charWindowHeightSqrt_of (hZ : ZeroFreqHeightSqrt) : CharWindowHeightSqrt := by
  intro N lo hi u t hN hlo hhi hwin hu1 humult hu11 ht0 hUT ψ hψ
  obtain ⟨c, hc, hwin⟩ := hwin
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 1))
  have hψ₀ : StrictMono (fun j => ψ (j + j₀)) := fun a b hab => hψ (by omega)
  obtain ⟨ψ₁, a, hψ₁, ha⟩ := exists_subseq_pointwise (fun j n => aArr u (t (ψ (j + j₀))) n)
    (fun j n => norm_aArr_le hu1 _ _)
  have hτ₁ : StrictMono (fun j => ψ (ψ₁ j + j₀)) := hψ₀.comp hψ₁
  have hN₁1 : ∀ j, 1 ≤ N (ψ (ψ₁ j + j₀)) := fun j =>
    hj₀ _ ((by omega : j₀ ≤ ψ₁ j + j₀).trans (hψ.id_le _))
  obtain ⟨ψ₂, hψ₂, ξ, hξ⟩ := exists_modelLimit (fun j => N (ψ (ψ₁ j + j₀))) (fun _ => u)
    (fun j => t (ψ (ψ₁ j + j₀))) hN₁1 (fun _ n => hu1 n)
  obtain ⟨C, hC, hmodel⟩ := model_height_bound_sqrt hZ (N := fun j => N (ψ (ψ₁ j + j₀)))
    (t := fun j => t (ψ (ψ₁ j + j₀))) (hN.comp hτ₁.tendsto_atTop) hN₁1 hu1 humult hu11
    (ht0.comp hτ₁.tendsto_atTop) (hUT.comp hτ₁) (fun n => ha n) hψ₂ hξ
  have hτ : StrictMono (fun j => ψ (ψ₁ (ψ₂ j) + j₀)) := hτ₁.comp hψ₂
  have hS : MeasurePreserving modelShift ξ ξ := by
    have hfl : IsPointLimit (fun j => ⌊(1 : ℝ) * (N (ψ (ψ₁ (ψ₂ j) + j₀)) : ℝ)⌋₊)
        (modelPoint (fun j => N (ψ (ψ₁ (ψ₂ j) + j₀))) (fun _ => u)
          (fun j => t (ψ (ψ₁ (ψ₂ j) + j₀)))) ξ := by
      have e : (fun j => ⌊(1 : ℝ) * (N (ψ (ψ₁ (ψ₂ j) + j₀)) : ℝ)⌋₊) =
          fun j => N (ψ (ψ₁ (ψ₂ j) + j₀)) := funext fun j => by rw [one_mul, Nat.floor_natCast]
      rw [e]; exact hξ
    exact IsPointLimit.measurePreserving_modelShift (u := fun _ => u)
      (hN.comp hτ.tendsto_atTop) (fun j => hN₁1 _) (fun _ n => hu1 n) one_pos hfl
      (fun j => by rw [one_mul, Nat.floor_natCast]; exact hN₁1 _)
  refine ⟨fun j => ψ₁ (ψ₂ j) + j₀, fun a b hab => by
    show ψ₁ (ψ₂ a) + j₀ < ψ₁ (ψ₂ b) + j₀
    have := hψ₁ (hψ₂ hab); omega,
    2 * C / c + 16, by positivity, ?_⟩
  intro M f hM hf hper H hH η hη
  obtain ⟨φ, hφ, hint⟩ := hmodel M f hM hf hper H hH
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨⟨K, hK⟩, ⟨B, hB⟩, -⟩ := hφ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hfb : ∀ n, ‖f n‖ ≤ 1 := hf.1
  have hH1 : 1 ≤ H := by omega
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  have hL : 0 < Real.sqrt (Real.log H) :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < H)))
  -- the parameters
  set δ : ℝ := c * η / (4 * ((1 + B) ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδB : δ * (1 + B) ^ 2 ≤ c * η / 4 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 + B), mul_pos hc hη]
  set κ : ℝ := δ * Real.sqrt η / (4 * H) with hκ
  have hκ0 : 0 < κ := by positivity
  -- the eventual facts
  have hE1 := empirical_le_of_model hu1 hξ (Eventually.of_forall fun j => hN₁1 _) hS hM hfb hper
    hH1 hK.continuous hB hint (η := c * η / 8) (by positivity)
  have hE2 := hτ.tendsto_atTop.eventually hwin
  have hE3 : ∀ᶠ j in atTop, |t (ψ (ψ₁ (ψ₂ j) + j₀))| / N (ψ (ψ₁ (ψ₂ j) + j₀)) < κ := by
    have h := ht0.comp hτ.tendsto_atTop
    have := (Metric.tendsto_nhds.mp h) κ hκ0
    filter_upwards [this] with j hj
    simpa [Real.dist_eq] using hj
  filter_upwards [hE1, hE2, hE3] with j h1 h2 h3
  have h1' : ((N (ψ (ψ₁ (ψ₂ j) + j₀)) : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N (ψ (ψ₁ (ψ₂ j) + j₀))),
      ‖shortMean (fun m => aArr u (t (ψ (ψ₁ (ψ₂ j) + j₀))) m * (f m * cntTwist ∅ 0 m)) H n -
        φ ((n : ℝ) / N (ψ (ψ₁ (ψ₂ j) + j₀)))‖ ^ 2 ≤ C / Real.sqrt (Real.log H) + c * η / 8 := h1
  have h2' : c * (N (ψ (ψ₁ (ψ₂ j) + j₀)) : ℝ) ≤
      (Finset.Icc (lo (ψ (ψ₁ (ψ₂ j) + j₀))) (hi (ψ (ψ₁ (ψ₂ j) + j₀)))).card := h2
  have h3' : |t (ψ (ψ₁ (ψ₂ j) + j₀))| / N (ψ (ψ₁ (ψ₂ j) + j₀)) < κ := h3
  have hNj1 : 1 ≤ N (ψ (ψ₁ (ψ₂ j) + j₀)) := hN₁1 (ψ₂ j)
  show heightDev (N (ψ (ψ₁ (ψ₂ j) + j₀)))
    (Finset.Icc (lo (ψ (ψ₁ (ψ₂ j) + j₀))) (hi (ψ (ψ₁ (ψ₂ j) + j₀)))) (t (ψ (ψ₁ (ψ₂ j) + j₀)))
    (fun n => f n * u n) H φ ≤ (2 * C / c + 16) / Real.sqrt (Real.log H) + η
  set n₀ := ψ (ψ₁ (ψ₂ j) + j₀) with hn₀
  set W := Finset.Icc (lo n₀) (hi n₀) with hW
  set Nj := N n₀ with hNj
  set tj := t n₀ with htj
  have hNpos : (0 : ℝ) < Nj := by exact_mod_cast hNj1
  have hWpos : (0 : ℝ) < W.card := lt_of_lt_of_le (by positivity) h2'
  have hW1 : ∀ n ∈ W, 1 ≤ n := fun n hn => (hlo _).trans (Finset.mem_Icc.mp hn).1
  have hWsub : W ⊆ Finset.Icc 1 Nj := fun n hn =>
    Finset.mem_Icc.mpr ⟨hW1 n hn, (Finset.mem_Icc.mp hn).2.trans (hhi _)⟩
  set s : ℝ := |tj| * H / (δ * Nj) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs4 : 4 * s ^ 2 ≤ η / 4 := by
    have hle : s ≤ Real.sqrt η / 4 := by
      rw [hs, div_le_iff₀ (by positivity)]
      have h := h3'
      rw [div_lt_iff₀ hNpos] at h
      calc |tj| * H ≤ κ * Nj * H := by gcongr
        _ = Real.sqrt η / 4 * (δ * Nj) := by rw [hκ]; field_simp
    have hsq : s ^ 2 ≤ (Real.sqrt η / 4) ^ 2 := pow_le_pow_left₀ hs0 hle 2
    have e : (Real.sqrt η / 4) ^ 2 = η / 16 := by rw [div_pow, Real.sq_sqrt hη.le]; norm_num
    linarith
  set X : ℕ → ℝ := fun n => ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, f (n + h) * u (n + h) -
    Complex.exp (((tj * Real.log n : ℝ) : ℂ) * Complex.I) * φ ((n : ℝ) / Nj)‖ with hX
  set Y : ℕ → ℝ := fun n => ‖shortMean (fun m => aArr u tj m * (f m * cntTwist ∅ 0 m)) H n -
    φ ((n : ℝ) / Nj)‖ with hY
  have h16 : 0 ≤ 16 / (H : ℝ) ^ 2 := by positivity
  have hpt : ∀ n ∈ W, X n ^ 2 ≤ 2 * Y n ^ 2 + (16 / (H : ℝ) ^ 2 + 4 * s ^ 2) +
      (if ¬ (δ * Nj ≤ n) then (1 + B) ^ 2 else 0) := by
    intro n hn
    have hn1 := hW1 n hn
    have hX0 : 0 ≤ X n := norm_nonneg _
    have hY0 : 0 ≤ Y n := norm_nonneg _
    by_cases hnδ : δ * Nj ≤ n
    · simp only [hnδ, not_true_eq_false, ↓reduceIte, add_zero]
      have hb : X n ≤ Y n + 2 / H + |tj| * H / n :=
        norm_shortSum_sub_le hfb hu1 tj hH1 hn1 (φ ((n : ℝ) / Nj))
      have hts : |tj| * H / n ≤ s := by
        rw [hs]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnδ
      have hXY : X n ≤ Y n + (2 / H + s) := by linarith
      have e16 : 16 / (H : ℝ) ^ 2 = 4 * (2 / H) ^ 2 := by ring
      calc X n ^ 2 ≤ (Y n + (2 / H + s)) ^ 2 := pow_le_pow_left₀ hX0 hXY 2
        _ ≤ 2 * Y n ^ 2 + 2 * (2 / H + s) ^ 2 := by nlinarith [sq_nonneg (Y n - (2 / H + s))]
        _ ≤ 2 * Y n ^ 2 + (16 / (H : ℝ) ^ 2 + 4 * s ^ 2) := by
            rw [e16]; nlinarith [sq_nonneg (2 / (H : ℝ) - s)]
    · simp only [hnδ, not_false_eq_true, ↓reduceIte]
      have hXB : X n ≤ 1 + B := by
        refine (norm_sub_le _ _).trans (add_le_add (norm_shortSum_le_one hfb hu1 hH1 n) ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hB _
      have : X n ^ 2 ≤ (1 + B) ^ 2 := pow_le_pow_left₀ hX0 hXB 2
      have := sq_nonneg (Y n)
      have := sq_nonneg s
      linarith
  have hsumX : ∑ n ∈ W, X n ^ 2 ≤ 2 * ∑ n ∈ Finset.Icc 1 Nj, Y n ^ 2 +
      W.card * (16 / (H : ℝ) ^ 2 + 4 * s ^ 2) + δ * Nj * (1 + B) ^ 2 := by
    calc ∑ n ∈ W, X n ^ 2 ≤ ∑ n ∈ W, (2 * Y n ^ 2 + (16 / (H : ℝ) ^ 2 + 4 * s ^ 2) +
          (if ¬ (δ * Nj ≤ n) then (1 + B) ^ 2 else 0)) := Finset.sum_le_sum hpt
      _ = 2 * ∑ n ∈ W, Y n ^ 2 + W.card * (16 / (H : ℝ) ^ 2 + 4 * s ^ 2) +
          ((W.filter fun n : ℕ => ¬ δ * Nj ≤ n).card : ℝ) * (1 + B) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 Nj, Y n ^ 2 + W.card * (16 / (H : ℝ) ^ 2 + 4 * s ^ 2) +
          δ * Nj * (1 + B) ^ 2 := by
          gcongr
          exact card_filter_lt_le W hW1 (by positivity)
  have hYs : ∑ n ∈ Finset.Icc 1 Nj, Y n ^ 2 ≤ Nj * (C / Real.sqrt (Real.log H) + c * η / 8) := by
    have h := h1'
    rw [inv_mul_le_iff₀ hNpos] at h
    exact h
  have a1 : 2 * (Nj * (C / Real.sqrt (Real.log H) + c * η / 8)) ≤
      (2 * C / c / Real.sqrt (Real.log H)) * W.card + (η / 4) * W.card := by
    have e1 : 2 * (Nj * (C / Real.sqrt (Real.log H) + c * η / 8)) =
        (2 * C / c / Real.sqrt (Real.log H)) * (c * Nj) + (η / 4) * (c * Nj) := by field_simp; ring
    rw [e1]
    gcongr
  have a2 : δ * Nj * (1 + B) ^ 2 ≤ (η / 4) * W.card := by
    calc δ * Nj * (1 + B) ^ 2 = (δ * (1 + B) ^ 2) * Nj := by ring
      _ ≤ (c * η / 4) * Nj := by gcongr
      _ = (η / 4) * (c * Nj) := by ring
      _ ≤ (η / 4) * W.card := by gcongr
  have hLH : Real.sqrt (Real.log H) ≤ (H : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos hH0
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    calc Real.log H ≤ H - 1 := this
      _ ≤ H * 1 := by linarith
      _ ≤ H * (H : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by positivity)
      _ = ((H : ℝ) ^ 2) ^ 2 := by ring
  have a3 : (W.card : ℝ) * (16 / (H : ℝ) ^ 2 + 4 * s ^ 2) ≤
      W.card * (16 / Real.sqrt (Real.log H) + η / 4) := by
    gcongr
  unfold heightDev
  rw [inv_mul_le_iff₀ hWpos]
  show ∑ n ∈ W, X n ^ 2 ≤ _
  have e : (2 * C / c + 16) / Real.sqrt (Real.log H) = 2 * C / c / Real.sqrt (Real.log H) + 16 / Real.sqrt (Real.log H) := by ring
  rw [e]
  nlinarith [hsumX, hYs, a1, a2, a3]

end Model

end

end GelfondSarnak.Morphic
