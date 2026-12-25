import GelfondSarnak.LocalLaws.MixedSparseBAsymp

/-!
# Mixed laws: Lemma `cllt:sparse` from its Baker side

Paper, Lemma `cllt:sparse` (Near cancellation, `appendices/pisot-laws.tex`).
`mixedSparse_of_baker` derives `MixedSparseStatement` from `MixedSparseBakerStatement`
(eqs. `cllt:jointheight` and `cllt:jointbaker`, the latter with `(log L)^κ` for `log L`, see
`MixedSparseInterface.lean`), through the abstract counting argument of `MixedSparseBCore.lean`:

* sorting by heights, factor `t!`;
* the compulsory cluster, with `ρ = 4 + K`, `K = C (log L)^κ` and
  `t₀ = ⌊c' log L / log log L⌋`, `c' = δ₀/(100(κ + 1))`; then `ρ^{t₀} ≤ L^{δ₀/100}`, so the
  cluster width `ρ^{t₀} log D` is at most `L^{δ₀/100} (log L)³`;
* eq. `cllt:jointcount`, with `Q = B₁ L^{1/2} (log L)^{13}` per free term;
* the final count, with `c = c'/8`.

The constant `c` depends on `η` and on `κ` (that is, on `q` and `η`), not on `C₀`, as in the
paper. The statement `MixedSparseStatement` is unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open scoped BigOperators
open Classical Filter

namespace SparseB

/-- `ρ^{t₀} ≤ e^{δ₀ ℓ/100}` for `ρ = 4 + C ℓ^κ` and `t₀ = ⌊c' ℓ / log ℓ⌋`,
`c' = δ₀/(100(κ + 1))` (the hint on the `κ` deviation). -/
theorem rho_pow_le (C κ δ₀ c' ℓ : ℝ) (hC : 0 < C) (hκ : 0 < κ) (hδ₀ : 0 < δ₀)
    (hc' : c' = δ₀ / (100 * (κ + 1))) (hℓ : Real.exp 1 ≤ ℓ) (h4C : 4 + C ≤ ℓ) :
    (4 + C * ℓ ^ κ) ^ ⌊c' * ℓ / Real.log ℓ⌋₊ ≤ Real.exp (δ₀ / 100 * ℓ) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hu1 : 1 ≤ Real.log ℓ := by
    have := Real.log_le_log (Real.exp_pos 1) hℓ
    rwa [Real.log_exp] at this
  have hu0 : 0 < Real.log ℓ := by linarith
  have hlk : 1 ≤ ℓ ^ κ := Real.one_le_rpow hℓ1 hκ.le
  have hρ : 4 + C * ℓ ^ κ ≤ ℓ ^ (κ + 1) := by
    rw [Real.rpow_add_one hℓ0.ne']
    nlinarith
  have hρ0 : 0 ≤ 4 + C * ℓ ^ κ := by positivity
  have hc'0 : 0 ≤ c' := by rw [hc']; positivity
  set t₀ := ⌊c' * ℓ / Real.log ℓ⌋₊
  have ht₀ : (t₀ : ℝ) ≤ c' * ℓ / Real.log ℓ :=
    Nat.floor_le (div_nonneg (mul_nonneg hc'0 hℓ0.le) hu0.le)
  calc (4 + C * ℓ ^ κ) ^ t₀ ≤ (ℓ ^ (κ + 1)) ^ t₀ := pow_le_pow_left₀ hρ0 hρ _
    _ = Real.exp (t₀ * (Real.log ℓ * (κ + 1))) := by
        rw [Real.rpow_def_of_pos hℓ0, ← Real.exp_nat_mul]
    _ ≤ Real.exp (δ₀ / 100 * ℓ) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : (t₀ : ℝ) * Real.log ℓ ≤ c' * ℓ := by
          have := mul_le_mul_of_nonneg_right ht₀ hu0.le
          rwa [div_mul_cancel₀ _ hu0.ne'] at this
        have h2 : c' * ℓ * (κ + 1) = δ₀ / 100 * ℓ := by
          rw [hc']
          field_simp
        have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ κ + 1)
        nlinarith

/-- The concrete context: `MixedMode` with frequencies `λ`, heights `H`, `D = D₁`,
`ε = e^{−L + w/2}`, `H_max = L − w`; the abstract count `SparseCtx.near_le` for it. -/
theorem mixed_near_le (q : ℕ) (η L : ℝ) (t : ℕ) (M : Finset MixedMode) (ω : MixedMode → ℝ)
    (hω : ∀ μ, 0 ≤ ω μ)
    (hD2 : 2 ≤ (mixedD1 L : ℝ)) (ht2D : 2 * (t : ℝ) ≤ mixedD1 L)
    (hεle : 4 * (mixedD1 L : ℝ) ^ 2 * Real.exp (-L + mixedW η L / 2) ≤
      Real.exp (-(L - mixedW η L)))
    (hgt : ∀ μ ∈ M, μ.height q ≤ L - mixedW η L)
    (hlam : ∀ μ ∈ M, ((mixedD1 L : ℝ) ^ 2)⁻¹ * Real.exp (-(μ.height q)) ≤ |μ.freq q| ∧
      |μ.freq q| ≤ (mixedD1 L : ℝ) ^ 2 * Real.exp (-(μ.height q)))
    (K : ℝ) (hK : 0 ≤ K)
    (hBk : ∀ v : List MixedMode, v ≠ [] → v.length ≤ t → (∀ x ∈ v, x ∈ M) →
      ∀ Hlo Hhi : ℝ, (∀ x ∈ v, Hlo ≤ x.height q ∧ x.height q ≤ Hhi) →
        (v.map (fun μ => μ.freq q)).sum ≠ 0 →
        Real.exp (-Hlo) * Real.exp (-(K * ((Hhi - Hlo) + Real.log (mixedD1 L)))) ≤
          |(v.map (fun μ => μ.freq q)).sum|)
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    (hclu : 2 * Real.exp (-L + mixedW η L / 2) ≤ Real.exp (-(L - mixedW η L)) *
      Real.exp (-(K * ((4 + K) ^ t₀ * Real.log (mixedD1 L)))))
    (A A₂ Q AΔ : ℝ)
    (hA : ∀ x, ∑ ν ∈ M, (if x ≤ ν.height q ∧ ν.height q ≤ x + 6 * Real.log (mixedD1 L)
      then ω ν else 0) ≤ A)
    (hA₂ : ∑ ν ∈ M, ω ν ≤ A₂) (hQ1 : 2 * A ≤ Q) (hQ2 : 2 * (A₂ * A) ≤ Q ^ 2)
    (hAΔ : ∀ x, ∑ ν ∈ M, (if x ≤ ν.height q ∧ ν.height q ≤ x + (4 + K) ^ t₀ *
      Real.log (mixedD1 L) then ω ν else 0) ≤ AΔ) :
    mixedNearWeight q η L t M ω ≤ (t.factorial : ℝ) * ((t + 1 : ℝ) *
      (if t₀ ≤ t then Q ^ (t - t₀) * (A₂ * AΔ ^ (t₀ - 1)) else 0)) := by
  let c : SparseCtx MixedMode :=
    { M := M, ω := ω, lam := fun μ => μ.freq q, hgt := fun μ => μ.height q,
      D := (mixedD1 L : ℝ), ε := Real.exp (-L + mixedW η L / 2),
      t := t, Hmax := L - mixedW η L, ω_nonneg := hω, two_le_D := hD2, t_le_D := ht2D,
      ε_pos := Real.exp_pos _, ε_le := hεle, hgt_le := hgt,
      lam_le := fun μ hμ => (hlam μ hμ).2,
      lam_ge := fun μ hμ => (inv_mul_le_iff₀ (by positivity)).1 (hlam μ hμ).1 }
  exact c.near_le K hK hBk t₀ ht₀ hclu A A₂ Q AΔ hA hA₂ hQ1 hQ2 hAΔ

/-! ## The analytic side conditions -/

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

theorem D_facts (L : ℝ) (hℓ2 : 2 ≤ Real.log L) :
    2 ≤ (mixedD1 L : ℝ) ∧ Real.log (mixedD1 L) ≤ Real.log L ^ 3 ∧
      0 ≤ Real.log (mixedD1 L) := by
  have hexp3 : Real.log L ^ 3 + 1 ≤ Real.exp (Real.log L ^ 3) := Real.add_one_le_exp _
  have h8 : (8 : ℝ) ≤ Real.log L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hℓ2 3
    norm_num at this
    linarith
  have hD2 : 2 ≤ (mixedD1 L : ℝ) := by
    have := le_mixedD1 L 2 (by push_cast; linarith)
    exact_mod_cast this
  exact ⟨hD2, log_mixedD1_le L (by linarith), Real.log_nonneg (by linarith)⟩

theorem two_t_le_D (L C₀ : ℝ) (t : ℕ) (hℓ2 : 2 ≤ Real.log L) (hC₀ℓ : C₀ ≤ Real.log L)
    (htC : (t : ℝ) ≤ C₀ * Real.log L) : 2 * (t : ℝ) ≤ mixedD1 L := by
  set ℓ := Real.log L
  have hexp3 : ℓ ^ 3 + 1 ≤ Real.exp (ℓ ^ 3) := Real.add_one_le_exp _
  have h' : ((2 * t : ℕ) : ℝ) ≤ Real.exp (ℓ ^ 3) := by
    push_cast
    have : (t : ℝ) ≤ ℓ * ℓ := htC.trans (mul_le_mul_of_nonneg_right hC₀ℓ (by linarith))
    nlinarith
  have := le_mixedD1 L (2 * t) h'
  exact_mod_cast this

theorem mixedW_eq (η L : ℝ) (hL0 : 0 < L) : mixedW η L = Real.exp (η / 3 * Real.log L) := by
  unfold mixedW
  rw [Real.rpow_def_of_pos hL0, mul_comm]

theorem eps_le_lemma (η L : ℝ) (hL0 : 0 < L)
    (h6 : 16 * Real.log L ^ 3 ≤ Real.exp (η / 3 * Real.log L))
    (h7 : 16 ≤ Real.exp (η / 3 * Real.log L)) :
    4 * (mixedD1 L : ℝ) ^ 2 * Real.exp (-L + mixedW η L / 2) ≤
      Real.exp (-(L - mixedW η L)) := by
  have hDle := mixedD1_le L
  have hD0 : (0 : ℝ) ≤ mixedD1 L := Nat.cast_nonneg _
  have hD2' : (mixedD1 L : ℝ) ^ 2 ≤ Real.exp (2 * Real.log L ^ 3) := by
    rw [show 2 * Real.log L ^ 3 = Real.log L ^ 3 + Real.log L ^ 3 by ring, Real.exp_add, sq]
    exact mul_le_mul hDle hDle hD0 (Real.exp_pos _).le
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsum : 4 + 2 * Real.log L ^ 3 ≤ mixedW η L / 2 := by rw [mixedW_eq η L hL0]; linarith
  calc 4 * (mixedD1 L : ℝ) ^ 2 * Real.exp (-L + mixedW η L / 2)
      ≤ Real.exp 4 * Real.exp (2 * Real.log L ^ 3) * Real.exp (-L + mixedW η L / 2) := by
        gcongr
    _ = Real.exp (4 + 2 * Real.log L ^ 3 + (-L + mixedW η L / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(L - mixedW η L)) := Real.exp_le_exp.2 (by linarith)

theorem clu_lemma (η L C κ : ℝ) (t₀ : ℕ) (hL0 : 0 < L) (hℓ1 : 1 ≤ Real.log L)
    (hC : 0 < C) (hρ : (4 + C * Real.log L ^ κ) ^ t₀ ≤ Real.exp (η / 3 / 100 * Real.log L))
    (hlogD : Real.log (mixedD1 L) ≤ Real.log L ^ 3) (hlogD0 : 0 ≤ Real.log (mixedD1 L))
    (h7 : 16 ≤ Real.exp (η / 3 * Real.log L))
    (h8 : 4 * C * Real.log L ^ (κ + 3) ≤ Real.exp (99 / 100 * (η / 3) * Real.log L)) :
    2 * Real.exp (-L + mixedW η L / 2) ≤ Real.exp (-(L - mixedW η L)) *
      Real.exp (-(C * Real.log L ^ κ * ((4 + C * Real.log L ^ κ) ^ t₀ *
        Real.log (mixedD1 L)))) := by
  set ℓ := Real.log L with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  set K := C * ℓ ^ κ with hK
  have hK0 : 0 ≤ K := by positivity
  have hw := mixedW_eq η L hL0
  rw [← hℓ] at hw
  set w := mixedW η L
  set Δc := (4 + K) ^ t₀ * Real.log (mixedD1 L)
  have hΔcle : Δc ≤ Real.exp (η / 3 / 100 * ℓ) * ℓ ^ 3 :=
    mul_le_mul hρ hlogD hlogD0 (Real.exp_pos _).le
  have hKΔ : K * Δc ≤ w / 4 := by
    have hk3 : ℓ ^ κ * ℓ ^ 3 = ℓ ^ (κ + 3) := by
      rw [Real.rpow_add hℓ0]
      norm_cast
    calc K * Δc ≤ C * ℓ ^ κ * (Real.exp (η / 3 / 100 * ℓ) * ℓ ^ 3) :=
          mul_le_mul_of_nonneg_left hΔcle hK0
      _ = C * ℓ ^ (κ + 3) * Real.exp (η / 3 / 100 * ℓ) := by rw [← hk3]; ring
      _ ≤ Real.exp (99 / 100 * (η / 3) * ℓ) / 4 * Real.exp (η / 3 / 100 * ℓ) := by
          gcongr
          linarith
      _ = w / 4 := by
          rw [hw, div_mul_eq_mul_div, ← Real.exp_add]
          ring_nf
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hw16 : 16 ≤ w := by rw [hw]; exact h7
  calc 2 * Real.exp (-L + w / 2) = Real.exp (Real.log 2 + (-L + w / 2)) := by
        rw [Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
    _ ≤ Real.exp (-(L - w) + -(K * Δc)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-(L - w)) * Real.exp (-(K * Δc)) := Real.exp_add _ _

/-- `2A ≤ Q` and `2 A₂ A ≤ Q²` for `Q = B₁ e^{ℓ/2} ℓ^{13}`. -/
theorem Q_conds (a ℓ L A A₂ : ℝ) (ha : 0 < a) (hℓ1 : 1 ≤ ℓ) (hLexp : L = Real.exp ℓ)
    (hA0 : 0 ≤ A)
    (hAle : A ≤ (6 * a + 2) * ℓ ^ 13) (hA₂le : A₂ ≤ (a + 2) * L * ℓ ^ 10) :
    2 * A ≤ 2 * (6 * a + 2) * (a + 2) * Real.exp (ℓ / 2) * ℓ ^ 13 ∧
      2 * (A₂ * A) ≤ (2 * (6 * a + 2) * (a + 2) * Real.exp (ℓ / 2) * ℓ ^ 13) ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hexp2 : 1 ≤ Real.exp (ℓ / 2) := Real.one_le_exp (by linarith)
  have hexpsq : Real.exp (ℓ / 2) ^ 2 = L := by
    rw [← Real.exp_nat_mul, hLexp]
    congr 1
    push_cast
    ring
  have hL0 : 0 < L := by rw [hLexp]; exact Real.exp_pos _
  constructor
  · have h0 : 0 ≤ (6 * a + 2) * ℓ ^ 13 := by positivity
    have h1 : 1 ≤ (a + 2) * Real.exp (ℓ / 2) := by nlinarith
    calc 2 * A ≤ 2 * ((6 * a + 2) * ℓ ^ 13) := by linarith
      _ ≤ 2 * ((6 * a + 2) * ℓ ^ 13) * ((a + 2) * Real.exp (ℓ / 2)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = 2 * (6 * a + 2) * (a + 2) * Real.exp (ℓ / 2) * ℓ ^ 13 := by ring
  · have hm : 1 ≤ (6 * a + 2) * (a + 2) := by nlinarith
    have hℓ26 : ℓ ^ 23 ≤ ℓ ^ 26 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have hm2 : 2 * ((6 * a + 2) * (a + 2)) ≤ 4 * ((6 * a + 2) * (a + 2)) ^ 2 := by nlinarith
    calc 2 * (A₂ * A) ≤ 2 * (((a + 2) * L * ℓ ^ 10) * ((6 * a + 2) * ℓ ^ 13)) := by
          gcongr
      _ = 2 * ((6 * a + 2) * (a + 2)) * (L * ℓ ^ 23) := by ring
      _ ≤ 4 * ((6 * a + 2) * (a + 2)) ^ 2 * (L * ℓ ^ 26) := by
          gcongr
      _ = (2 * (6 * a + 2) * (a + 2) * Real.exp (ℓ / 2) * ℓ ^ 13) ^ 2 := by
          rw [show (2 * (6 * a + 2) * (a + 2) * Real.exp (ℓ / 2) * ℓ ^ 13) ^ 2 =
            4 * ((6 * a + 2) * (a + 2)) ^ 2 * (Real.exp (ℓ / 2) ^ 2 * ℓ ^ 26) by ring, hexpsq]

/-- `AΔ = (Δ a + 2) ℓ^{10} ≤ e^{ℓ/8}` for the cluster width `Δ ≤ e^{δ₀ ℓ/100} ℓ³`. -/
theorem AΔ_le (a ℓ δ₀ Δ : ℝ) (ha : 0 < a) (hℓ1 : 1 ≤ ℓ) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ < 1 / 12)
    (hΔ : Δ ≤ Real.exp (δ₀ / 100 * ℓ) * ℓ ^ 3)
    (h9 : (a + 2) * ℓ ^ 13 ≤ Real.exp (1 / 16 * ℓ)) :
    (Δ * a + 2) * ℓ ^ 10 ≤ Real.exp (ℓ / 8) := by
  have hℓ0 : 0 < ℓ := by linarith
  have he16 : Real.exp (δ₀ / 100 * ℓ) ≤ Real.exp (1 / 16 * ℓ) :=
    Real.exp_le_exp.2 (by nlinarith)
  have he16' : 1 ≤ Real.exp (1 / 16 * ℓ) := Real.one_le_exp (by positivity)
  have hΔ' : Δ ≤ Real.exp (1 / 16 * ℓ) * ℓ ^ 3 :=
    hΔ.trans (mul_le_mul_of_nonneg_right he16 (by positivity))
  have hℓ3' : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
  have hℓ10 : 0 ≤ ℓ ^ 10 := by positivity
  have h2 : (2 : ℝ) ≤ 2 * (Real.exp (1 / 16 * ℓ) * ℓ ^ 3) := by nlinarith
  calc (Δ * a + 2) * ℓ ^ 10 = Δ * a * ℓ ^ 10 + 2 * ℓ ^ 10 := by ring
    _ ≤ Real.exp (1 / 16 * ℓ) * ℓ ^ 3 * a * ℓ ^ 10 +
          2 * (Real.exp (1 / 16 * ℓ) * ℓ ^ 3) * ℓ ^ 10 := by
        gcongr
    _ = (a + 2) * ℓ ^ 13 * Real.exp (1 / 16 * ℓ) := by ring
    _ ≤ Real.exp (1 / 16 * ℓ) * Real.exp (1 / 16 * ℓ) := by gcongr
    _ = Real.exp (ℓ / 8) := by rw [← Real.exp_add]; ring_nf

end SparseB

open SparseB

/-- Paper: Lemma `cllt:sparse` (Near cancellation), counting side: eqs. `cllt:jointheight`
and `cllt:jointbaker` (in the form `MixedSparseBakerStatement`, with `(log L)^κ`) imply the
lemma. Proof: sorting (factor `t!`), the longest zero prefix, the compulsory cluster of
`t₀ = ⌊δ₀ log L/(100(κ + 1) log log L)⌋` terms in a height window of width
`L^{δ₀/100} (log L)³`, eq. `cllt:jointcount` for the prefix and the tail, and the final count;
the constant is `c = δ₀/(800(κ + 1))`, `δ₀ = η/3`. -/
theorem mixedSparse_of_baker (hB : MixedSparseBakerStatement) : MixedSparseStatement := by
  intro q hq η hη0 hη1
  obtain ⟨C, κ, hC, hκ, hB'⟩ := hB q hq η hη0 hη1
  have hδ₀0 : 0 < η / 3 := by positivity
  have hδ₀1 : η / 3 < 1 / 12 := by linarith
  have hc'0 : 0 < η / 3 / (100 * (κ + 1)) := by positivity
  refine ⟨η / 3 / (100 * (κ + 1)) / 8, by positivity, ?_⟩
  intro C₀ hC₀
  obtain ⟨L₁, hL₁⟩ := hB' C₀ hC₀
  have hev : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ AsympOK q (η / 3) C κ C₀ (η / 3 / (100 * (κ + 1))) (Real.log L) :=
    (eventually_gt_atTop 0).and (Real.tendsto_log_atTop.eventually
      (asympOK_eventually q (η / 3) C κ C₀ _ hδ₀0 hC₀ hc'0))
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max L₁ L₂, fun L hL t ht1 htC M ω hMadm hω hW => ?_⟩
  obtain ⟨hBh, hBb⟩ := hL₁ L (le_of_max_le_left hL)
  obtain ⟨hL0, hok⟩ := hL₂ L (le_of_max_le_right hL)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hok
  have hℓ2 : 2 ≤ Real.log L := two_le_exp_one.trans h1
  have hℓ1 : 1 ≤ Real.log L := by linarith
  have hℓ0 : 0 < Real.log L := by linarith
  have hu1 : 1 ≤ Real.log (Real.log L) := by
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hu0 : 0 < Real.log (Real.log L) := by linarith
  have hLexp : L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
  have hL1 : 1 ≤ L := by rw [hLexp]; exact Real.one_le_exp hℓ0.le
  have hℓ3 : Real.log L ^ (3 : ℝ) = Real.log L ^ 3 := by
    exact_mod_cast Real.rpow_natCast (Real.log L) 3
  have hℓ13 : Real.log L ^ (13 : ℝ) = Real.log L ^ 13 := by
    exact_mod_cast Real.rpow_natCast (Real.log L) 13
  rw [hℓ3] at h6
  rw [hℓ13] at h9
  have ha0 := gridA_pos hq
  obtain ⟨hD2, hlogD, hlogD0⟩ := D_facts L hℓ2
  have hw0 : 0 ≤ mixedW η L := by rw [mixedW_eq η L hL0]; exact (Real.exp_pos _).le
  -- eq. `cllt:jointbaker` for lists
  have hBk : ∀ v : List MixedMode, v ≠ [] → v.length ≤ t → (∀ x ∈ v, x ∈ M) →
      ∀ Hlo Hhi : ℝ, (∀ x ∈ v, Hlo ≤ x.height q ∧ x.height q ≤ Hhi) →
        (v.map (fun μ => μ.freq q)).sum ≠ 0 →
        Real.exp (-Hlo) * Real.exp (-(C * Real.log L ^ κ *
          ((Hhi - Hlo) + Real.log (mixedD1 L)))) ≤ |(v.map (fun μ => μ.freq q)).sum| := by
    intro v hv hvt hvM Hlo Hhi hH hS
    have hsum : (∑ i : Fin v.length, (v[i.val]).freq q) = (v.map (fun μ => μ.freq q)).sum :=
      sum_getElem_eq v (fun μ => μ.freq q)
    have hvC : (v.length : ℝ) ≤ C₀ * Real.log L :=
      le_trans (by exact_mod_cast hvt) htC
    have := hBb v.length (fun i => v[i.val]) (List.length_pos_of_ne_nil hv) hvC
      (fun i => hMadm _ (hvM _ (List.getElem_mem _))) Hlo Hhi
      (fun i => hH _ (List.getElem_mem _)) (by rw [hsum]; exact hS)
    rw [hsum] at this
    refine le_trans (le_of_eq ?_) this
    congr 3
    ring
  -- the cluster length and width
  have ht₀1 : 1 ≤ ⌊η / 3 / (100 * (κ + 1)) * Real.log L / Real.log (Real.log L)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hu0]; linarith)
  have hρ := rho_pow_le C κ (η / 3) _ (Real.log L) hC hκ hδ₀0 rfl h1 h5
  set t₀ := ⌊η / 3 / (100 * (κ + 1)) * Real.log L / Real.log (Real.log L)⌋₊ with ht₀
  have hclu := clu_lemma η L C κ t₀ hL0 hℓ1 hC hρ hlogD hlogD0 h7 h8
  have hK0 : 0 ≤ C * Real.log L ^ κ := by positivity
  have hΔc0 : 0 ≤ (4 + C * Real.log L ^ κ) ^ t₀ * Real.log (mixedD1 L) := by positivity
  have hΔcle : (4 + C * Real.log L ^ κ) ^ t₀ * Real.log (mixedD1 L) ≤
      Real.exp (η / 3 / 100 * Real.log L) * Real.log L ^ 3 :=
    mul_le_mul hρ hlogD hlogD0 (Real.exp_pos _).le
  -- window weights
  have hwin : ∀ x Δ : ℝ, 0 ≤ Δ →
      ∑ ν ∈ M, (if x ≤ ν.height q ∧ ν.height q ≤ x + Δ then ω ν else 0) ≤
        (Δ * gridA q + 2) * Real.log L ^ 10 := by
    intro x Δ hΔ
    have := mixed_win_le q hq M ω hω (Real.log L ^ 10) hW x Δ hΔ
    have e : Δ / Real.log mixedPhi + Δ / Real.log q + 2 = Δ * gridA q + 2 := by
      unfold gridA; ring
    rw [e] at this
    exact this
  have hA₂ : ∑ ν ∈ M, ω ν ≤ (L * gridA q + 2) * Real.log L ^ 10 := by
    have e : ∑ ν ∈ M, ω ν =
        ∑ ν ∈ M, (if 0 ≤ ν.height q ∧ ν.height q ≤ 0 + L then ω ν else 0) := by
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hadm := hMadm ν hν
      have hcond : (0 : ℝ) ≤ ν.height q ∧ ν.height q ≤ 0 + L :=
        ⟨by linarith [hadm.1], by linarith [hadm.2.1]⟩
      exact (ite_eq_left hcond).symm
    rw [e]
    exact hwin 0 L (by linarith)
  have hAle : (6 * Real.log (mixedD1 L) * gridA q + 2) * Real.log L ^ 10 ≤
      (6 * gridA q + 2) * Real.log L ^ 13 := by
    have hℓ13le : Real.log L ^ 10 ≤ Real.log L ^ 13 := pow_le_pow_right₀ hℓ1 (by norm_num)
    calc (6 * Real.log (mixedD1 L) * gridA q + 2) * Real.log L ^ 10
        = 6 * gridA q * (Real.log (mixedD1 L) * Real.log L ^ 10) + 2 * Real.log L ^ 10 := by ring
      _ ≤ 6 * gridA q * (Real.log L ^ 3 * Real.log L ^ 10) + 2 * Real.log L ^ 13 := by gcongr
      _ = (6 * gridA q + 2) * Real.log L ^ 13 := by ring
  have hA₂le : (L * gridA q + 2) * Real.log L ^ 10 ≤ (gridA q + 2) * L * Real.log L ^ 10 := by
    have : L * gridA q + 2 ≤ (gridA q + 2) * L := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  obtain ⟨hQ1, hQ2⟩ := Q_conds (gridA q) (Real.log L) L _ _ ha0 hℓ1 hLexp (by positivity)
    hAle hA₂le
  -- the abstract count
  have hmain := mixed_near_le q η L t M ω hω hD2 (two_t_le_D L C₀ t hℓ2 (by linarith) htC)
    (eps_le_lemma η L hL0 h6 h7) (fun μ hμ => (hMadm μ hμ).2.1)
    (fun μ hμ => hBh μ (hMadm μ hμ)) _ hK0 hBk t₀ ht₀1 hclu _ _ _ _
    (fun x => hwin x _ (by positivity)) hA₂ hQ1 hQ2 (fun x => hwin x _ hΔc0)
  refine hmain.trans ?_
  split_ifs with hle
  swap
  · simp only [mul_zero]
    positivity
  -- the final count
  have hB₁ : gridB q = 2 * (6 * gridA q + 2) * (gridA q + 2) := rfl
  have hQle : 2 * (6 * gridA q + 2) * (gridA q + 2) * Real.exp (Real.log L / 2) *
      Real.log L ^ 13 ≤ Real.exp (Real.log L / 2 + 14 * Real.log (Real.log L)) := by
    rw [← hB₁]
    calc gridB q * Real.exp (Real.log L / 2) * Real.log L ^ 13
        ≤ Real.log L * Real.exp (Real.log L / 2) * Real.log L ^ 13 := by gcongr
      _ = Real.exp (Real.log L / 2) * Real.log L ^ 14 := by ring
      _ = Real.exp (Real.log L / 2 + 14 * Real.log (Real.log L)) := by
          rw [Real.exp_add, exp_log_pow hℓ0 14]
          norm_num
  have hA₂le' : (L * gridA q + 2) * Real.log L ^ 10 ≤
      Real.exp (Real.log L + 11 * Real.log (Real.log L)) := by
    calc (L * gridA q + 2) * Real.log L ^ 10 ≤ (gridA q + 2) * L * Real.log L ^ 10 := hA₂le
      _ ≤ Real.log L * L * Real.log L ^ 10 := by gcongr
      _ = Real.exp (Real.log L) * Real.log L ^ 11 := by rw [← hLexp]; ring
      _ = Real.exp (Real.log L + 11 * Real.log (Real.log L)) := by
          rw [Real.exp_add, exp_log_pow hℓ0 11]
          norm_num
  have hAΔle := AΔ_le (gridA q) (Real.log L) (η / 3) _ ha0 hℓ1 hδ₀0 hδ₀1 hΔcle h9
  exact final_ineq q (η / 3) C κ C₀ _ hC₀ hc'0 L hL0
    ⟨h1, h2, h3, h4, h5, by rw [hℓ3]; exact h6, h7, h8, by rw [hℓ13]; exact h9, h10, h11⟩
    t htC t₀ ht₀ hle _ _ _ (by positivity) hQle (by positivity) hA₂le' (by positivity) hAΔle

end GelfondSarnak.LocalLaws
