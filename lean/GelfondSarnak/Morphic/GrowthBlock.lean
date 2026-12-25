import GelfondSarnak.Morphic.GrowthLim
import GelfondSarnak.Morphic.PerronLimit
import GelfondSarnak.MorphicInputs.PerronFrobenius

/-!
# Growth of a positive block with forcing

Paper, Appendix E, before `d:word-growth-type`: "To see this restrict to reachable components.
The maximal Perron value is the only eigenvalue of that modulus after powering; a connecting path
gives a positive lower bound of its exponential order. Jordan expansion supplies the leading
polynomial and its positive coefficient."

Here the Jordan expansion is replaced by three elementary estimates for a recurrence
`x_{j+1} = B x_j + R_j` with a strictly positive block `B` (Perron value `Λ`, positive
eigenvectors `r`, `ℓ`) and a forcing `R_j` of growth type `(μ, e)`:
* `μ < Λ` (or no forcing): `x_j ∼ κ Λ^j r` (oscillation contraction, summable forcing);
* `μ = Λ`: `x_j ∼ κ j^{e+1} Λ^j r` (oscillation contraction, Cesàro step);
* `μ > Λ`: `x_j ∼ j^e μ^j y` with `μ y = B y + C` (contraction in the `ℓ`-weighted norm).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- Oscillation contraction: `Q_{j+1} = ρ_j W Q_j + o(1)` with a row-stochastic matrix `W` with
entries `≥ δ > 0` and `0 ≤ ρ_j ≤ 1`; if a convex combination of `Q_j` converges, every coordinate
converges to the same limit. -/
theorem tendsto_of_osc {ι : Type} [Fintype ι] [Nonempty ι] (W : ι → ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ b c, δ ≤ W b c) (hWs : ∀ b, ∑ c, W b c = 1)
    (π : ι → ℝ) (hπ : ∀ b, 0 ≤ π b) (hπs : ∑ b, π b = 1)
    (Q : ℕ → ι → ℝ) (ρ : ℕ → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    (hE : ∀ b, Tendsto (fun j => Q (j + 1) b - ρ j * ∑ c, W b c * Q j c) atTop (𝓝 0))
    {z : ℝ} (hz : Tendsto (fun j => ∑ b, π b * Q j b) atTop (𝓝 z)) (b : ι) :
    Tendsto (fun j => Q j b) atTop (𝓝 z) := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  set mx : ℕ → ℝ := fun j => Finset.univ.sup' hne (Q j) with hmx
  set mn : ℕ → ℝ := fun j => Finset.univ.inf' hne (Q j) with hmn
  have hle_mx : ∀ j c, Q j c ≤ mx j := fun j c => Finset.le_sup' (Q j) (Finset.mem_univ c)
  have hmn_le : ∀ j c, mn j ≤ Q j c := fun j c => Finset.inf'_le (Q j) (Finset.mem_univ c)
  set E : ℕ → ι → ℝ := fun j b => Q (j + 1) b - ρ j * ∑ c, W b c * Q j c with hEdef
  set Et : ℕ → ℝ := fun j => ∑ b, |E j b| with hEt
  have hEt0 : Tendsto Et atTop (𝓝 0) := by
    have : Tendsto Et atTop (𝓝 (∑ _b : ι, |(0 : ℝ)|)) :=
      tendsto_finsetSum _ fun b _ => (hE b).abs
    simpa using this
  have hEle : ∀ j b, |E j b| ≤ Et j := fun j b =>
    Finset.single_le_sum (f := fun b => |E j b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have hW0 : ∀ b c, 0 ≤ W b c := fun b c => hδ.le.trans (hW b c)
  have hδ1 : δ ≤ 1 := by
    obtain ⟨b0⟩ := ‹Nonempty ι›
    have := Finset.single_le_sum (f := W b0) (fun c _ => hW0 b0 c) (Finset.mem_univ b0)
    rw [hWs] at this
    linarith [hW b0 b0]
  have hup : ∀ j b, ∑ c, W b c * Q j c ≤ mx j - δ * (mx j - mn j) := by
    intro j b
    obtain ⟨c₀, -, hc₀⟩ := Finset.exists_mem_eq_inf' hne (Q j)
    have h1 : ∑ c, W b c * Q j c = mx j - ∑ c, W b c * (mx j - Q j c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hWs, one_mul]
      ring
    have h2 : W b c₀ * (mx j - Q j c₀) ≤ ∑ c, W b c * (mx j - Q j c) :=
      Finset.single_le_sum (f := fun c => W b c * (mx j - Q j c))
        (fun c _ => mul_nonneg (hW0 b c) (by linarith [hle_mx j c])) (Finset.mem_univ c₀)
    have h3 : δ * (mx j - mn j) ≤ W b c₀ * (mx j - Q j c₀) := by
      have e : mn j = Q j c₀ := hc₀
      rw [e]
      exact mul_le_mul_of_nonneg_right (hW b c₀) (by linarith [hle_mx j c₀])
    linarith
  have hlo : ∀ j b, mn j + δ * (mx j - mn j) ≤ ∑ c, W b c * Q j c := by
    intro j b
    obtain ⟨c₁, -, hc₁⟩ := Finset.exists_mem_eq_sup' hne (Q j)
    have h1 : ∑ c, W b c * Q j c = mn j + ∑ c, W b c * (Q j c - mn j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hWs, one_mul]
      ring
    have h2 : W b c₁ * (Q j c₁ - mn j) ≤ ∑ c, W b c * (Q j c - mn j) :=
      Finset.single_le_sum (f := fun c => W b c * (Q j c - mn j))
        (fun c _ => mul_nonneg (hW0 b c) (by linarith [hmn_le j c])) (Finset.mem_univ c₁)
    have h3 : δ * (mx j - mn j) ≤ W b c₁ * (Q j c₁ - mn j) := by
      have e : mx j = Q j c₁ := hc₁
      rw [e]
      exact mul_le_mul_of_nonneg_right (hW b c₁) (by linarith [hmn_le j c₁])
    linarith
  have hosc : ∀ j, mx (j + 1) - mn (j + 1) ≤ (1 - δ) * (mx j - mn j) + 2 * Et j := by
    intro j
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup' hne (Q (j + 1))
    obtain ⟨c', -, hc'⟩ := Finset.exists_mem_eq_inf' hne (Q (j + 1))
    have e1 : mx (j + 1) = Q (j + 1) c := hc
    have e2 : mn (j + 1) = Q (j + 1) c' := hc'
    have q1 : Q (j + 1) c = ρ j * ∑ x, W c x * Q j x + E j c := by simp [hEdef]
    have q2 : Q (j + 1) c' = ρ j * ∑ x, W c' x * Q j x + E j c' := by simp [hEdef]
    have a1 := hup j c
    have a2 := hlo j c'
    have hosc0 : 0 ≤ mx j - mn j := by linarith [hle_mx j c, hmn_le j c]
    have k1 : ρ j * ∑ x, W c x * Q j x - ρ j * ∑ x, W c' x * Q j x ≤
        ρ j * ((1 - 2 * δ) * (mx j - mn j)) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (hρ0 j)
    have k2 : ρ j * ((1 - 2 * δ) * (mx j - mn j)) ≤ (1 - δ) * (mx j - mn j) := by
      calc ρ j * ((1 - 2 * δ) * (mx j - mn j)) ≤ ρ j * ((1 - δ) * (mx j - mn j)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (hρ0 j)
        _ ≤ 1 * ((1 - δ) * (mx j - mn j)) :=
            mul_le_mul_of_nonneg_right (hρ1 j) (mul_nonneg (by linarith) hosc0)
        _ = _ := one_mul _
    have k3 := le_abs_self (E j c)
    have k4 := neg_abs_le (E j c')
    rw [e1, e2, q1, q2]
    linarith [hEle j c, hEle j c']
  have hosc0 : Tendsto (fun j => mx j - mn j) atTop (𝓝 0) :=
    tendsto_zero_of_contract hδ hδ1 (fun j => by linarith [hle_mx j b, hmn_le j b]) hosc
      (by simpa using hEt0.const_mul 2)
  have hzlo : ∀ j, mn j ≤ ∑ c, π c * Q j c := fun j => by
    calc mn j = ∑ c, π c * mn j := by rw [← Finset.sum_mul, hπs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hmn_le j c) (hπ c)
  have hzhi : ∀ j, ∑ c, π c * Q j c ≤ mx j := fun j => by
    calc ∑ c, π c * Q j c ≤ ∑ c, π c * mx j :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hle_mx j c) (hπ c)
      _ = mx j := by rw [← Finset.sum_mul, hπs, one_mul]
  have hd : Tendsto (fun j => Q j b - ∑ c, π c * Q j c) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) hosc0
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hle_mx j b, hmn_le j b, hzlo j, hzhi j]
  have := hd.add hz
  simpa using this

/-- A positive function on a finite nonempty type has a positive lower bound. -/
theorem exists_pos_lower {α : Type} [Finite α] [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, δ ≤ f a := by
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min f
  exact ⟨f a₀, hf a₀, ha₀⟩

/-- The left-eigenvector identity for the recurrence. -/
theorem ell_rec {ι : Type} [Fintype ι] (B : ι → ι → ℝ) {Λ : ℝ} (ℓ : ι → ℝ)
    (hℓB : ∀ c, ∑ b, ℓ b * B b c = Λ * ℓ c) (x R : ℕ → ι → ℝ)
    (hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b) (j : ℕ) :
    ∑ b, ℓ b * x (j + 1) b = Λ * ∑ c, ℓ c * x j c + ∑ b, ℓ b * R j b := by
  simp only [hrec, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := hℓB c
  calc ∑ b, ℓ b * (B b c * x j c) = (∑ b, ℓ b * B b c) * x j c := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = Λ * ℓ c * x j c := by rw [h]
    _ = Λ * (ℓ c * x j c) := by ring

/-- The normalized `ℓ`-mass `Z_j = ℓ·x_j / Λ^j` is `Z_0` plus the summed forcing. -/
theorem ell_mass_eq {ι : Type} [Fintype ι] (B : ι → ι → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (ℓ : ι → ℝ)
    (hℓB : ∀ c, ∑ b, ℓ b * B b c = Λ * ℓ c) (x R : ℕ → ι → ℝ)
    (hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b) (j : ℕ) :
    (∑ b, ℓ b * x j b) / Λ ^ j =
      ∑ b, ℓ b * x 0 b + ∑ i ∈ range j, (∑ b, ℓ b * R i b) / Λ ^ (i + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ell_rec B ℓ hℓB x R hrec j, pow_succ]
    field_simp

/-- The positive block with the oscillation contraction: given the limit of the normalized
`ℓ`-mass and a negligible forcing, every coordinate has the growth limit `κ r_b`. -/
theorem block_osc {ι : Type} [Fintype ι] [Nonempty ι] (B : ι → ι → ℝ) (hB : ∀ b c, 0 < B b c)
    {Λ : ℝ} (hΛ : 0 < Λ) (r ℓ : ι → ℝ) (hr : ∀ b, 0 < r b) (hℓ : ∀ b, 0 < ℓ b)
    (hBr : ∀ b, ∑ c, B b c * r c = Λ * r b)
    (x R : ℕ → ι → ℝ) (hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b) (d : ℕ)
    (hres : ∀ b, Tendsto (fun j : ℕ => R j b / (((j : ℝ) + 1) ^ d * Λ ^ (j + 1))) atTop (𝓝 0))
    {Zs : ℝ}
    (hZ : Tendsto (fun j : ℕ => (∑ b, ℓ b * x j b) / ((j : ℝ) ^ d * Λ ^ j)) atTop (𝓝 Zs))
    (b : ι) :
    GrowthLim (fun j => x j b) d Λ (Zs / (∑ c, ℓ c * r c) * r b) := by
  classical
  set S := ∑ c, ℓ c * r c with hS
  have hS0 : 0 < S := Finset.sum_pos (fun c _ => mul_pos (hℓ c) (hr c)) Finset.univ_nonempty
  set W : ι → ι → ℝ := fun b c => B b c * r c / (Λ * r b) with hWdef
  have hWpos : ∀ b c, 0 < W b c := fun b c => by
    have := hB b c; have := hr b; have := hr c
    simp only [hWdef]; positivity
  obtain ⟨δ, hδ, hδW⟩ := exists_pos_lower (fun p : ι × ι => W p.1 p.2) (fun p => hWpos p.1 p.2)
  have hWs : ∀ b, ∑ c, W b c = 1 := by
    intro b
    have := hr b
    simp only [hWdef]
    rw [← Finset.sum_div, hBr b]
    field_simp
  set π : ι → ℝ := fun c => ℓ c * r c / S with hπdef
  have hπ : ∀ c, 0 ≤ π c := fun c => by
    have := hℓ c; have := hr c
    simp only [hπdef]; positivity
  have hπs : ∑ c, π c = 1 := by
    simp only [hπdef]
    rw [← Finset.sum_div, ← hS]
    field_simp
  set Q : ℕ → ι → ℝ := fun j b => x j b / ((j : ℝ) ^ d * Λ ^ j * r b) with hQ
  set ρ : ℕ → ℝ := fun j => ((j : ℝ) / ((j : ℝ) + 1)) ^ d with hρ
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by simp only [hρ]; positivity
  have hρ1 : ∀ j, ρ j ≤ 1 := fun j => by
    simp only [hρ]
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have hE : ∀ b, Tendsto (fun j => Q (j + 1) b - ρ j * ∑ c, W b c * Q j c) atTop (𝓝 0) := by
    intro b
    have hrb := hr b
    have h := (hres b).div_const (r b)
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have key : ∀ c, ρ j * (W b c * Q j c) =
        B b c * x j c / (((j : ℝ) + 1) ^ d * Λ ^ (j + 1) * r b) := by
      intro c
      have := hr c
      simp only [hρ, hWdef, hQ]
      rw [div_pow, pow_succ]
      field_simp
    rw [Finset.mul_sum, Finset.sum_congr rfl fun c _ => key c, ← Finset.sum_div]
    simp only [hQ]
    rw [hrec j b]
    push_cast
    field_simp
    ring
  have hz : Tendsto (fun j => ∑ c, π c * Q j c) atTop (𝓝 (Zs / S)) := by
    refine (hZ.div_const S).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [div_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := hr c
    simp only [hπdef, hQ]
    field_simp
  have hlim := tendsto_of_osc W hδ (fun b c => hδW (b, c)) hWs π hπ hπs Q ρ hρ0 hρ1 hE hz b
  unfold GrowthLim
  refine (hlim.mul_const (r b)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have := hr b
  simp only [hQ]
  field_simp

/-- Case `μ < Λ` (or no forcing): summable forcing, `x_j ∼ κ Λ^j r`. -/
theorem block_sub {ι : Type} [Fintype ι] [Nonempty ι] (B : ι → ι → ℝ) (hB : ∀ b c, 0 < B b c)
    {Λ : ℝ} (hΛ : 0 < Λ) (r ℓ : ι → ℝ) (hr : ∀ b, 0 < r b) (hℓ : ∀ b, 0 < ℓ b)
    (hBr : ∀ b, ∑ c, B b c * r c = Λ * r b) (hℓB : ∀ c, ∑ b, ℓ b * B b c = Λ * ℓ c)
    (x R : ℕ → ι → ℝ) (hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b)
    (hx0 : ∀ b, 0 < x 0 b) (hR0 : ∀ j b, 0 ≤ R j b)
    (hsum : ∀ b, Summable (fun j => R j b / Λ ^ j)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ b, GrowthLim (fun j => x j b) 0 Λ (κ * r b) := by
  set s : ℕ → ℝ := fun i => (∑ b, ℓ b * R i b) / Λ ^ (i + 1) with hs
  have hss : Summable s := by
    have : Summable (fun i => ∑ b, ℓ b / Λ * (R i b / Λ ^ i)) :=
      summable_sum fun b _ => (hsum b).mul_left (ℓ b / Λ)
    refine this.congr fun i => ?_
    simp only [hs, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_succ]
    field_simp
  set Z0 := ∑ b, ℓ b * x 0 b with hZ0def
  have hZ0 : 0 < Z0 := Finset.sum_pos (fun b _ => mul_pos (hℓ b) (hx0 b)) Finset.univ_nonempty
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    simp only [hs]
    exact div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hℓ b).le (hR0 i b)) (by positivity)
  set Zs := Z0 + ∑' i, s i with hZsdef
  have hZs : 0 < Zs := by
    have : 0 ≤ ∑' i, s i := tsum_nonneg hs0
    linarith
  have hZ : Tendsto (fun j : ℕ => (∑ b, ℓ b * x j b) / ((j : ℝ) ^ 0 * Λ ^ j)) atTop (𝓝 Zs) := by
    have h := (hss.hasSum.tendsto_sum_nat).const_add Z0
    refine h.congr fun j => ?_
    rw [pow_zero, one_mul, ell_mass_eq B hΛ ℓ hℓB x R hrec j]
  have hres : ∀ b, Tendsto (fun j : ℕ => R j b / (((j : ℝ) + 1) ^ 0 * Λ ^ (j + 1))) atTop
      (𝓝 0) := by
    intro b
    have h := ((hsum b).tendsto_atTop_zero).div_const Λ
    rw [zero_div] at h
    refine h.congr fun j => ?_
    rw [pow_zero, one_mul, pow_succ, div_div]
  have hS : 0 < ∑ c, ℓ c * r c :=
    Finset.sum_pos (fun c _ => mul_pos (hℓ c) (hr c)) Finset.univ_nonempty
  exact ⟨Zs / ∑ c, ℓ c * r c, div_pos hZs hS,
    fun b => block_osc B hB hΛ r ℓ hr hℓ hBr x R hrec 0 hres hZ b⟩

/-- Case `μ = Λ`: `x_j ∼ κ j^{e+1} Λ^j r`. -/
theorem block_crit {ι : Type} [Fintype ι] [Nonempty ι] (B : ι → ι → ℝ) (hB : ∀ b c, 0 < B b c)
    {Λ : ℝ} (hΛ : 0 < Λ) (r ℓ : ι → ℝ) (hr : ∀ b, 0 < r b) (hℓ : ∀ b, 0 < ℓ b)
    (hBr : ∀ b, ∑ c, B b c * r c = Λ * r b) (hℓB : ∀ c, ∑ b, ℓ b * B b c = Λ * ℓ c)
    (x R : ℕ → ι → ℝ) (hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b)
    (e : ℕ) (C : ι → ℝ) (hC0 : ∀ b, 0 ≤ C b) (hC : ∃ b, 0 < C b)
    (hRlim : ∀ b, GrowthLim (fun j => R j b) e Λ (C b)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ b, GrowthLim (fun j => x j b) (e + 1) Λ (κ * r b) := by
  set s : ℕ → ℝ := fun i => (∑ b, ℓ b * R i b) / Λ ^ (i + 1) with hs
  set σ := (∑ b, ℓ b * C b) / Λ with hσdef
  have hσ : 0 < σ := by
    obtain ⟨b0, hb0⟩ := hC
    have : 0 < ∑ b, ℓ b * C b := lt_of_lt_of_le (mul_pos (hℓ b0) hb0)
      (Finset.single_le_sum (f := fun b => ℓ b * C b)
        (fun b _ => mul_nonneg (hℓ b).le (hC0 b)) (Finset.mem_univ b0))
    positivity
  have hsl : Tendsto (fun i : ℕ => s i / (i : ℝ) ^ e) atTop (𝓝 σ) := by
    have h : Tendsto (fun i : ℕ => ∑ b, ℓ b * (R i b / ((i : ℝ) ^ e * Λ ^ i))) atTop
        (𝓝 (∑ b, ℓ b * C b)) :=
      tendsto_finsetSum _ fun b _ => Filter.Tendsto.const_mul (ℓ b) (hRlim b)
    refine (h.div_const Λ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    simp only [hs]
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_succ]
    field_simp
  have hcs := tendsto_sum_div_pow hsl
  set Z0 := ∑ b, ℓ b * x 0 b with hZ0def
  have hZ : Tendsto (fun j : ℕ => (∑ b, ℓ b * x j b) / ((j : ℝ) ^ (e + 1) * Λ ^ j)) atTop
      (𝓝 (σ / ((e : ℝ) + 1))) := by
    have h0 : Tendsto (fun j : ℕ => Z0 / (j : ℝ) ^ (e + 1)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop (Nat.succ_ne_zero e)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul Z0
      rw [mul_zero] at this
      refine this.congr fun j => ?_
      simp [div_eq_mul_inv]
    have h := h0.add hcs
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [mul_comm ((j : ℝ) ^ (e + 1)), ← div_div, ell_mass_eq B hΛ ℓ hℓB x R hrec j, add_div]
  have hres : ∀ b, Tendsto (fun j : ℕ => R j b / (((j : ℝ) + 1) ^ (e + 1) * Λ ^ (j + 1)))
      atTop (𝓝 0) := by
    intro b
    have h1 : Tendsto (fun j : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ e * (1 / ((j : ℝ) + 1)) / Λ)
        atTop (𝓝 (1 ^ e * 0 / Λ)) :=
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).pow e).mul
        tendsto_one_div_add_atTop_nhds_zero_nat).div_const Λ
    have h := Filter.Tendsto.mul (hRlim b) h1
    rw [one_pow, mul_zero, zero_div, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [div_pow, pow_succ, pow_succ]
    field_simp
  have hS : 0 < ∑ c, ℓ c * r c :=
    Finset.sum_pos (fun c _ => mul_pos (hℓ c) (hr c)) Finset.univ_nonempty
  exact ⟨σ / ((e : ℝ) + 1) / ∑ c, ℓ c * r c, by positivity,
    fun b => block_osc B hB hΛ r ℓ hr hℓ hBr x R hrec (e + 1) hres hZ b⟩

/-- Case `μ > Λ`: `x_j ∼ j^e μ^j y` with the positive solution of `μ y = B y + C`. -/
theorem block_super {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (B : ι → ι → ℝ)
    (hB : ∀ b c, 0 < B b c) {Λ : ℝ} (hΛ : 0 < Λ) (ℓ : ι → ℝ) (hℓ : ∀ b, 0 < ℓ b)
    (hℓB : ∀ c, ∑ b, ℓ b * B b c = Λ * ℓ c)
    (x R : ℕ → ι → ℝ) (hx0 : ∀ j b, 0 ≤ x j b)
    (hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b)
    {μ : ℝ} (hμ : Λ < μ) (e : ℕ) (C : ι → ℝ) (hC0 : ∀ b, 0 ≤ C b) (hC : ∃ b, 0 < C b)
    (hRlim : ∀ b, GrowthLim (fun j => R j b) e μ (C b)) :
    ∃ y : ι → ℝ, (∀ b, 0 < y b) ∧ ∀ b, GrowthLim (fun j => x j b) e μ (y b) := by
  have hμ0 : 0 < μ := hΛ.trans hμ
  set nrm : (ι → ℝ) → ℝ := fun v => ∑ b, ℓ b * |v b| with hnrm
  have hnrm0 : ∀ v, 0 ≤ nrm v := fun v =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hℓ b).le (abs_nonneg _)
  have hBn : ∀ v : ι → ℝ, nrm (fun b => ∑ c, B b c * v c) ≤ Λ * nrm v := by
    intro v
    calc nrm (fun b => ∑ c, B b c * v c) ≤ ∑ b, ℓ b * ∑ c, B b c * |v c| := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hℓ b).le
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
          rw [abs_mul, abs_of_pos (hB b c)]
      _ = ∑ c, (∑ b, ℓ b * B b c) * |v c| := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = Λ * nrm v := by
          simp only [hnrm, hℓB, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
  have hcoord : ∀ v : ι → ℝ, ∀ b, |v b| ≤ nrm v / ℓ b := by
    intro v b
    rw [le_div_iff₀ (hℓ b)]
    have := Finset.single_le_sum (f := fun b => ℓ b * |v b|)
      (fun b _ => mul_nonneg (hℓ b).le (abs_nonneg _)) (Finset.mem_univ b)
    linarith [mul_comm (|v b|) (ℓ b)]
  -- the fixed point `μ y = B y + C`
  set A : Matrix ι ι ℝ := μ • (1 : Matrix ι ι ℝ) - Matrix.of B with hA
  have hAv : ∀ v : ι → ℝ, ∀ b, (A.mulVec v) b = μ * v b - ∑ c, B b c * v c := by
    intro v b
    simp [hA, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  have hinj : Function.Injective A.mulVec := by
    intro v w hvw
    have h0 : ∀ b, μ * (v - w) b = ∑ c, B b c * (v - w) c := by
      intro b
      have h := congrFun hvw b
      rw [hAv, hAv] at h
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith
    have h1 : μ * nrm (v - w) ≤ Λ * nrm (v - w) := by
      have h := hBn (v - w)
      have e : nrm (fun b => ∑ c, B b c * (v - w) c) = μ * nrm (v - w) := by
        simp only [hnrm, ← h0, abs_mul, abs_of_pos hμ0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      linarith
    have h2 : nrm (v - w) = 0 := by nlinarith [hnrm0 (v - w)]
    funext b
    have h3 := hcoord (v - w) b
    rw [h2, zero_div] at h3
    have h4 : (v - w) b = 0 := abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))
    simpa [sub_eq_zero] using h4
  obtain ⟨y, hy⟩ :=
    (Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinj)) C
  have hyeq : ∀ b, μ * y b = ∑ c, B b c * y c + C b := by
    intro b
    have h := congrFun hy b
    rw [hAv] at h
    linarith
  -- convergence in the `ℓ`-weighted norm
  set Q : ℕ → ι → ℝ := fun j b => x j b / ((j : ℝ) ^ e * μ ^ j) with hQ
  set ρ : ℕ → ℝ := fun j => ((j : ℝ) / ((j : ℝ) + 1)) ^ e with hρ
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by simp only [hρ]; positivity
  have hρ1 : ∀ j, ρ j ≤ 1 := fun j => by
    simp only [hρ]
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow e
  set D : ℕ → ι → ℝ := fun j b => Q j b - y b with hD
  set Er : ℕ → ι → ℝ := fun j b => D (j + 1) b - ρ j / μ * ∑ c, B b c * D j c with hErdef
  have hEr : ∀ b, Tendsto (fun j => Er j b) atTop (𝓝 0) := by
    intro b
    have h : Tendsto (fun j => R j b / ((j : ℝ) ^ e * μ ^ j) * ρ j / μ - ρ j * C b / μ +
        (ρ j - 1) * y b) atTop (𝓝 (C b * 1 / μ - 1 * C b / μ + (1 - 1) * y b)) :=
      (((Filter.Tendsto.mul (hRlim b) hρlim).div_const μ).sub ((hρlim.mul_const (C b)).div_const μ)).add
        ((hρlim.sub_const 1).mul_const (y b))
    have e0 : C b * 1 / μ - 1 * C b / μ + (1 - 1) * y b = 0 := by ring
    rw [e0] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hBy : ∑ c, B b c * y c = μ * y b - C b := by linarith [hyeq b]
    simp only [hErdef, hD, hQ]
    have hsum : ∑ c, B b c * (x j c / ((j : ℝ) ^ e * μ ^ j) - y c) =
        (∑ c, B b c * x j c) / ((j : ℝ) ^ e * μ ^ j) - ∑ c, B b c * y c := by
      rw [Finset.sum_div]
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsum, hBy, hrec j b, hρ]
    push_cast
    rw [div_pow]
    field_simp
    ring
  have hErN : Tendsto (fun j => nrm (Er j)) atTop (𝓝 0) := by
    have : Tendsto (fun j => nrm (Er j)) atTop (𝓝 (∑ b : ι, ℓ b * |(0 : ℝ)|)) :=
      tendsto_finsetSum _ fun b _ => ((hEr b).abs).const_mul (ℓ b)
    simpa using this
  have hstep : ∀ j, nrm (D (j + 1)) ≤ (1 - (1 - Λ / μ)) * nrm (D j) + nrm (Er j) := by
    intro j
    have hdec : D (j + 1) = fun b => ρ j / μ * ∑ c, B b c * D j c + Er j b := by
      funext b
      simp only [hErdef]
      ring
    have h1 : nrm (D (j + 1)) ≤ ρ j / μ * nrm (fun b => ∑ c, B b c * D j c) + nrm (Er j) := by
      calc nrm (D (j + 1)) = ∑ b, ℓ b * |ρ j / μ * (∑ c, B b c * D j c) + Er j b| := by
            rw [hdec]
        _ ≤ ∑ b, (ρ j / μ * (ℓ b * |∑ c, B b c * D j c|) + ℓ b * |Er j b|) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have h := abs_add_le (ρ j / μ * (∑ c, B b c * D j c)) (Er j b)
            rw [abs_mul, abs_of_nonneg (div_nonneg (hρ0 j) hμ0.le)] at h
            have := hℓ b
            nlinarith
        _ = ρ j / μ * nrm (fun b => ∑ c, B b c * D j c) + nrm (Er j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 := hBn (D j)
    have h3 : ρ j / μ * nrm (fun b => ∑ c, B b c * D j c) ≤ Λ / μ * nrm (D j) := by
      calc ρ j / μ * nrm (fun b => ∑ c, B b c * D j c) ≤ ρ j / μ * (Λ * nrm (D j)) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg (hρ0 j) hμ0.le)
        _ ≤ 1 / μ * (Λ * nrm (D j)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hρ1 j) hμ0.le)
              (mul_nonneg hΛ.le (hnrm0 _))
        _ = Λ / μ * nrm (D j) := by ring
    have e : 1 - (1 - Λ / μ) = Λ / μ := by ring
    rw [e]
    linarith
  have hδ : 0 < 1 - Λ / μ := by
    rw [sub_pos, div_lt_one hμ0]
    exact hμ
  have hδ1 : 1 - Λ / μ ≤ 1 := by
    have : 0 < Λ / μ := div_pos hΛ hμ0
    linarith
  have hN := tendsto_zero_of_contract hδ hδ1 (fun j => hnrm0 _) hstep hErN
  have hQlim : ∀ b, Tendsto (fun j => Q j b) atTop (𝓝 (y b)) := by
    intro b
    have h : Tendsto (fun j => D j b) atTop (𝓝 0) := by
      have h' := hN.div_const (ℓ b)
      rw [zero_div] at h'
      refine squeeze_zero_norm (fun j => ?_) h'
      rw [Real.norm_eq_abs]
      exact hcoord (D j) b
    have := h.add_const (y b)
    simpa [hD] using this
  have hy0 : ∀ b, 0 ≤ y b := fun b =>
    ge_of_tendsto' (hQlim b) fun j => div_nonneg (hx0 j b) (by positivity)
  have hypos : ∀ b, 0 < y b := by
    intro b
    by_contra hb
    have hb0 : y b = 0 := le_antisymm (not_lt.mp hb) (hy0 b)
    have h1 := hyeq b
    rw [hb0, mul_zero] at h1
    have hall : ∀ c, y c = 0 := by
      intro c
      have hs : ∑ c, B b c * y c ≤ 0 := by linarith [hC0 b]
      have hc := Finset.single_le_sum (f := fun c => B b c * y c)
        (fun c _ => mul_nonneg (hB b c).le (hy0 c)) (Finset.mem_univ c)
      have h2 : B b c * y c = 0 := le_antisymm (hc.trans hs) (mul_nonneg (hB b c).le (hy0 c))
      exact (mul_eq_zero.mp h2).resolve_left (hB b c).ne'
    obtain ⟨b', hb'⟩ := hC
    have h2 := hyeq b'
    simp only [hall, mul_zero, Finset.sum_const_zero, zero_add] at h2
    linarith
  exact ⟨y, hypos, fun b => hQlim b⟩

/-- A strictly positive block with a forcing that vanishes or has a growth type: every coordinate
has a growth type with a positive constant. -/
theorem block_growth (hPF : MorphicInputs.PerronPositive) {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (B : ι → ι → ℝ) (hB : ∀ b c, 0 < B b c) (x R : ℕ → ι → ℝ)
    (hx : ∀ j b, 0 < x j b) (hR0 : ∀ j b, 0 ≤ R j b)
    (hrec : ∀ j b, x (j + 1) b = ∑ c, B b c * x j c + R j b)
    (hforce : (∀ j b, R j b = 0) ∨ ∃ μ : ℝ, 0 < μ ∧ ∃ e : ℕ, ∃ C : ι → ℝ, (∀ b, 0 ≤ C b) ∧
      (∃ b, 0 < C b) ∧ ∀ b, GrowthLim (fun j => R j b) e μ (C b)) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ, ∃ κ : ι → ℝ, (∀ b, 0 < κ b) ∧
      ∀ b, GrowthLim (fun j => x j b) d lam (κ b) := by
  obtain ⟨Λ, hΛ, ⟨r, hr, hBr, -⟩, ⟨ℓ, hℓ, hℓB, -⟩, -⟩ := hPF ι (Matrix.of B) hB
  have hBr' : ∀ b, ∑ c, B b c * r c = Λ * r b := fun b => by
    have := congrFun hBr b
    simpa [Matrix.mulVec, dotProduct] using this
  have hℓB' : ∀ c, ∑ b, ℓ b * B b c = Λ * ℓ c := fun c => by
    have := congrFun hℓB c
    simpa [Matrix.vecMul, dotProduct] using this
  have sub : (∀ b, Summable (fun j => R j b / Λ ^ j)) → ∃ lam : ℝ, 0 < lam ∧ ∃ d : ℕ,
      ∃ κ : ι → ℝ, (∀ b, 0 < κ b) ∧ ∀ b, GrowthLim (fun j => x j b) d lam (κ b) := by
    intro hs
    obtain ⟨κ, hκ, h⟩ := block_sub B hB hΛ r ℓ hr hℓ hBr' hℓB' x R hrec (fun b => hx 0 b) hR0 hs
    exact ⟨Λ, hΛ, 0, fun b => κ * r b, fun b => mul_pos hκ (hr b), h⟩
  rcases hforce with h0 | ⟨μ, hμ, e, C, hC0, hC, hRl⟩
  · exact sub fun b => by simp [h0]
  · rcases lt_trichotomy μ Λ with hlt | heq | hgt
    · refine sub fun b => ?_
      have hg : Summable (fun j : ℕ => (j : ℝ) ^ e * (μ / Λ) ^ j) := by
        have h := summable_pow_mul_geometric_of_norm_lt_one e (r := μ / Λ)
          (by rw [Real.norm_eq_abs, abs_of_pos (div_pos hμ hΛ), div_lt_one hΛ]; exact hlt)
        simpa using h
      refine summable_of_isBigO_nat hg ?_
      have h1 := Filter.Tendsto.isBigO_one ℝ (hRl b)
      have h2 := h1.mul (Asymptotics.isBigO_refl (fun j : ℕ => (j : ℝ) ^ e * (μ / Λ) ^ j) atTop)
      refine h2.congr' ?_ (Eventually.of_forall fun j => one_mul _)
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      rw [div_pow]
      field_simp
    · subst heq
      obtain ⟨κ, hκ, h⟩ := block_crit B hB hΛ r ℓ hr hℓ hBr' hℓB' x R hrec e C hC0 hC hRl
      exact ⟨μ, hμ, e + 1, fun b => κ * r b, fun b => mul_pos hκ (hr b), h⟩
    · obtain ⟨y, hy, h⟩ := block_super B hB hΛ ℓ hℓ hℓB' x R (fun j b => (hx j b).le) hrec hgt
        e C hC0 hC hRl
      exact ⟨μ, hμ, e, y, hy, h⟩

end

end GelfondSarnak.Morphic
