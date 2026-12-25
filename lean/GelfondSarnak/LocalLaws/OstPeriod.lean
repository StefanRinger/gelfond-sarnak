import GelfondSarnak.LocalLaws.OstPeriodD
import GelfondSarnak.LocalLaws.OstCut

/-!
# Period constants (Paragraph "Period constants", addition)

Paper, `cllt:ostrowski-laws`, Paragraph "Period constants", (cllt:o-linear):
`M_L = (log λ)'(0) s log X/log λ(0) + O(1)`, `V_L = (log λ)''(0) s log X/log λ(0) + O(1)`,
"In particular these constants are positive by Lemma `cllt:o-mgf`."

From `ost_period_core` (one residue class of `L` modulo `p`), `log q_L = s log X + O(1)`
(`ostCutOrder_holds`) and, for the positivity, `M_L, V_L ≥ cL` (`ostMeanVarOrder_holds`).
`λ(0) > 1` comes from the period product at zero (`ost_mat0_facts`, `ost_roots_facts`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Matrix Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_var_le (hb : Bounded a A) (L : ℕ) : ostWordVar a L ≤ ((A : ℝ) * L) ^ 2 := by
  rw [ostWordVar_eq hb]
  have hq := cost_q_pos_real hb L
  have h1 : (∑ v ∈ range (q a L), (z a v : ℝ) ^ 2) ≤ q a L * ((A : ℝ) * L) ^ 2 := by
    have : ∀ v ∈ range (q a L), (z a v : ℝ) ^ 2 ≤ ((A : ℝ) * L) ^ 2 := by
      intro v hv
      have h := ost_z_le hb (Finset.mem_range.mp hv)
      have h' : (z a v : ℝ) ≤ (A : ℝ) * L := by exact_mod_cast h
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : (∑ v ∈ range (q a L), (z a v : ℝ) ^ 2) / q a L ≤ ((A : ℝ) * L) ^ 2 := by
    rw [div_le_iff₀ hq]; linarith
  nlinarith [sq_nonneg (ostWordMean a L)]

/-- The bounded regime: `L ≤ Lb`, `0 ≤ log X ≤ Y`. -/
theorem ost_period_small (hb : Bounded a A) {L Lb : ℕ} (hL : L ≤ Lb) {μ σ ℓ s lX Y : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 ≤ s) (hlX : 0 ≤ lX) (hY : lX ≤ Y) :
    |ostWordMean a L - μ * s * lX / ℓ| ≤ A * Lb + |μ| * s * Y / ℓ ∧
      |ostWordVar a L - σ * s * lX / ℓ| ≤ ((A : ℝ) * Lb) ^ 2 + |σ| * s * Y / ℓ := by
  have hLr : (L : ℝ) ≤ Lb := by exact_mod_cast hL
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hM0 := ostWordMean_nonneg a L
  have hM1 := ostWordMean_le hb L
  have hV0 := ostWordVar_nonneg a L
  have hV1 := ost_var_le hb L
  have hALb : (A : ℝ) * L ≤ A * Lb := mul_le_mul_of_nonneg_left hLr hA0
  have hsq : ((A : ℝ) * L) ^ 2 ≤ ((A : ℝ) * Lb) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hALb 2
  have hterm : ∀ c : ℝ, |c * s * lX / ℓ| ≤ |c| * s * Y / ℓ := by
    intro c
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hlX, abs_of_pos hℓ]
    apply div_le_div_of_nonneg_right _ hℓ.le
    exact mul_le_mul_of_nonneg_left hY (by positivity)
  constructor
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hM0]
    linarith [hterm μ]
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hV0]
    linarith [hterm σ]

/-- Paper: `cllt:ostrowski-laws`, Paragraph "Period constants", (cllt:o-linear), with the
positivity of the constants and `λ(0) > 1`. -/
theorem ostPeriodConstants_holds : OstPeriodConstantsStatement := by
  intro a A hb p N hper l₀ hl₀ hN
  obtain ⟨k, rfl⟩ : ∃ k, l₀ = k + 2 := ⟨l₀ - 2, by omega⟩
  have hp : 1 ≤ p := hper.1
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨htr, hdet, hdisc, hdet0⟩ := ost_mat0_facts hb (by omega : 1 ≤ k + 2) hp
  obtain ⟨hΛ1, -, -, -, -, -, -⟩ := ost_roots_facts htr hdet hdisc hdet0
  have hL1 : 1 < ostPerron a (k + 2) p 0 := hΛ1
  -- the constants of the residue classes
  have hcore := fun r => ost_period_core hb hper hN r
  choose Kf hKf using hcore
  set Kp := ∑ r ∈ range p, |Kf r| with hKp
  have hKp0 : 0 ≤ Kp := Finset.sum_nonneg fun r _ => abs_nonneg _
  have hKr : ∀ r, r < p → Kf r ≤ Kp := fun r hr =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |Kf r|)
      (fun r _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have hcls : ∀ L : ℕ, k ≤ L → ∃ n : ℕ,
      |Real.log (q a L) - n * Real.log (ostPerron a (k + 2) p 0)| ≤ Kp ∧
      |ostWordMean a L - n * ostPerMu a (k + 2) p| ≤ Kp ∧
      |ostWordVar a L - n * ostPerSigma2 a (k + 2) p| ≤ Kp := by
    intro L hL
    have hL' : L = k + (L - k) / p * p + (L - k) % p := by
      have := Nat.div_add_mod (L - k) p
      rw [mul_comm] at this
      omega
    obtain ⟨h1, h2, h3⟩ := hKf ((L - k) % p) ((L - k) / p)
    have hr := hKr ((L - k) % p) (Nat.mod_lt _ (by omega))
    rw [← hL'] at h1 h2 h3
    exact ⟨(L - k) / p, h1.trans hr, h2.trans hr, h3.trans hr⟩
  -- positivity
  obtain ⟨cV, CV, hcV, LV, hMV⟩ := ostMeanVarOrder_holds a A hb
  have hlarge : ∀ F : ℕ → ℝ, (∀ L, LV ≤ L → cV * L ≤ F L) → ∀ μ : ℝ,
      (∀ n : ℕ, F (k + n * p + 0) ≤ n * μ + Kp) → 0 < μ := by
    intro F hF μ hμ
    by_contra hneg
    push Not at hneg
    set n : ℕ := ⌈Kp / (cV * p)⌉₊ + LV + 1 with hn
    have hn1 : Kp / (cV * p) + 1 ≤ n := by
      have := Nat.le_ceil (Kp / (cV * p))
      have : ((⌈Kp / (cV * p)⌉₊ + LV + 1 : ℕ) : ℝ) = ⌈Kp / (cV * p)⌉₊ + LV + 1 := by push_cast; ring
      have : (0 : ℝ) ≤ LV := Nat.cast_nonneg _
      rw [hn]; push_cast; linarith
    have hLV : LV ≤ k + n * p + 0 := by
      have : n ≤ n * p := Nat.le_mul_of_pos_right n (by omega)
      omega
    have h1 := hF _ hLV
    have h2 := hμ n
    have h3 : (n : ℝ) * μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    have h4 : cV * ((k + n * p + 0 : ℕ) : ℝ) ≥ cV * ((n : ℝ) * p) := by
      apply mul_le_mul_of_nonneg_left _ hcV.le
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have h5 : cV * ((n : ℝ) * p) ≥ cV * p * (Kp / (cV * p) + 1) := by
      rw [show cV * ((n : ℝ) * p) = cV * p * n by ring]
      exact mul_le_mul_of_nonneg_left hn1 (by positivity)
    have h6 : cV * p * (Kp / (cV * p) + 1) = Kp + cV * p := by
      field_simp
    have h7 : 0 < cV * p := by positivity
    linarith
  have hμ : 0 < ostPerMu a (k + 2) p := by
    refine hlarge (ostWordMean a) (fun L hL => (hMV L hL).1) _ fun n => ?_
    obtain ⟨-, h2, -⟩ := hKf 0 n
    have := hKr 0 (by omega)
    have := (abs_le.mp h2).2
    linarith
  have hσ : 0 < ostPerSigma2 a (k + 2) p := by
    refine hlarge (ostWordVar a) (fun L hL => (hMV L hL).2.2.1) _ fun n => ?_
    obtain ⟨-, -, h3⟩ := hKf 0 n
    have := hKr 0 (by omega)
    have := (abs_le.mp h3).2
    linarith
  refine ⟨hL1, hμ, hσ, fun s hs => ?_⟩
  -- the linear expressions
  set μ := ostPerMu a (k + 2) p
  set σ := ostPerSigma2 a (k + 2) p
  set ℓ := Real.log (ostPerron a (k + 2) p 0) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos hL1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb s hs
  set X₂ := max X₁ 2 with hX₂
  set Lb := costcFirst a (X₂ ^ s) with hLb
  have hC₁ : ∀ X : ℝ, X₂ ≤ X → |Real.log (q a (ostCut a s X)) - s * Real.log X| ≤
      |Real.log C₁| := by
    intro X hX
    have hX0 : 0 < X := by
      have : (2 : ℝ) ≤ X₂ := le_max_right _ _
      linarith
    obtain ⟨h1, h2, -, -⟩ := hcut X (le_trans (le_max_left _ _) hX)
    have hXs : 0 < X ^ s := pow_pos hX0 s
    have hq0 : 0 < (q a (ostCut a s X) : ℝ) := cost_q_pos_real hb _
    have hC0 : 0 < C₁ := by
      by_contra h
      push Not at h
      have : C₁ * X ^ s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hXs.le
      linarith
    have e1 : Real.log (X ^ s) = s * Real.log X := Real.log_pow X s
    have l1 : s * Real.log X ≤ Real.log (q a (ostCut a s X)) := by
      rw [← e1]; exact Real.log_le_log hXs h1
    have l2 : Real.log (q a (ostCut a s X)) ≤ Real.log C₁ + s * Real.log X := by
      rw [← e1, ← Real.log_mul hC0.ne' hXs.ne']; exact Real.log_le_log hq0 h2
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log C₁), neg_abs_le (Real.log C₁)]
  set E := Kp + (|μ| + |σ|) * (Kp + |Real.log C₁|) / ℓ with hE
  set F1 := (A : ℝ) * k + ((A : ℝ) * k) ^ 2 + (|μ| + |σ|) * s * (k / c₁) / ℓ with hF1
  set F2 := (A : ℝ) * Lb + ((A : ℝ) * Lb) ^ 2 + (|μ| + |σ|) * s * |Real.log X₂| / ℓ with hF2
  have hE0 : 0 ≤ E := by positivity
  have hF10 : 0 ≤ F1 := by positivity
  have hF20 : 0 ≤ F2 := by positivity
  refine ⟨E + F1 + F2, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rcases le_or_gt X₂ X with hXX | hXX
  · obtain ⟨-, -, hlow, -⟩ := hcut X (le_trans (le_max_left _ _) hXX)
    set L := ostCut a s X with hLdef
    rcases le_or_gt k L with hkL | hkL
    · -- the main regime
      obtain ⟨n, h1, h2, h3⟩ := hcls L hkL
      have hC := hC₁ X hXX
      have hnl : |(n : ℝ) - s * Real.log X / ℓ| ≤ (Kp + |Real.log C₁|) / ℓ := by
        have e : (n : ℝ) - s * Real.log X / ℓ =
            ((n * ℓ - Real.log (q a L)) + (Real.log (q a L) - s * Real.log X)) / ℓ := by
          field_simp
          ring
        rw [e, abs_div, abs_of_pos hℓ0]
        apply div_le_div_of_nonneg_right _ hℓ0.le
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm]
        linarith
      have key : ∀ (W c : ℝ), |W - n * c| ≤ Kp → |c| * ((Kp + |Real.log C₁|) / ℓ) ≤
          (|μ| + |σ|) * (Kp + |Real.log C₁|) / ℓ →
          |W - c * s * Real.log X / ℓ| ≤ E + F1 + F2 := by
        intro W c hW hc
        have e : W - c * s * Real.log X / ℓ = (W - n * c) + c * (n - s * Real.log X / ℓ) := by
          field_simp
          ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left hnl (abs_nonneg c)
        linarith
      have hμle : |μ| * ((Kp + |Real.log C₁|) / ℓ) ≤ (|μ| + |σ|) * (Kp + |Real.log C₁|) / ℓ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg σ]) (by positivity)
      have hσle : |σ| * ((Kp + |Real.log C₁|) / ℓ) ≤ (|μ| + |σ|) * (Kp + |Real.log C₁|) / ℓ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg μ]) (by positivity)
      exact ⟨key _ μ h2 hμle, key _ σ h3 hσle⟩
    · -- `L < k`
      have hY : Real.log X ≤ k / c₁ := by
        rw [le_div_iff₀ hc₁]
        have : (L : ℝ) < k := by exact_mod_cast hkL
        linarith
      obtain ⟨hm, hv⟩ := ost_period_small hb hkL.le (μ := μ) (σ := σ) hℓ0
        (by positivity : (0 : ℝ) ≤ s) hlX hY
      have hμ' : |μ| * s * (k / c₁) / ℓ ≤ (|μ| + |σ|) * s * (k / c₁) / ℓ := by
        apply div_le_div_of_nonneg_right _ hℓ0.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg σ]) (by positivity)
      have hσ' : |σ| * s * (k / c₁) / ℓ ≤ (|μ| + |σ|) * s * (k / c₁) / ℓ := by
        apply div_le_div_of_nonneg_right _ hℓ0.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg μ]) (by positivity)
      have hA0 : (0 : ℝ) ≤ A * k := by positivity
      have hA1 : (0 : ℝ) ≤ ((A : ℝ) * k) ^ 2 := by positivity
      constructor <;> linarith
  · -- `X < X₂`: `L` is bounded
    have hLL : ostCut a s X ≤ Lb := by
      apply ost_first_le hb
      have h1 : X ^ s ≤ X₂ ^ s := pow_le_pow_left₀ hX0.le hXX.le s
      exact h1.trans (ost_le_q_first hb _)
    have hY : Real.log X ≤ |Real.log X₂| :=
      (Real.log_le_log hX0 hXX.le).trans (le_abs_self _)
    obtain ⟨hm, hv⟩ := ost_period_small hb hLL (μ := μ) (σ := σ) hℓ0
      (by positivity : (0 : ℝ) ≤ s) hlX hY
    have hμ' : |μ| * s * |Real.log X₂| / ℓ ≤ (|μ| + |σ|) * s * |Real.log X₂| / ℓ := by
      apply div_le_div_of_nonneg_right _ hℓ0.le
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg σ]) (by positivity)
    have hσ' : |σ| * s * |Real.log X₂| / ℓ ≤ (|μ| + |σ|) * s * |Real.log X₂| / ℓ := by
      apply div_le_div_of_nonneg_right _ hℓ0.le
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg μ]) (by positivity)
    have hA0 : (0 : ℝ) ≤ A * Lb := by positivity
    have hA1 : (0 : ℝ) ≤ ((A : ℝ) * Lb) ^ 2 := by positivity
    constructor <;> linarith

end GelfondSarnak.LocalLaws
