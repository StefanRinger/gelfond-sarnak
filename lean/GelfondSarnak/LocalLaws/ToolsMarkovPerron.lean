import GelfondSarnak.LocalLaws.Statements

/-!
# Lemma `a:markov-moments`, the finite chain

Paper, `sections/local-limit-tools.tex`, Lemma `a:markov-moments`,
first steps of the proof: for a stochastic matrix whose power `P^N` is positive, the columns of
`P^n` equalize geometrically (Doeblin contraction), a stationary probability row exists, every
stationary probability row is positive and is the limit of every row of `P^n`, and `I − P + 1π`
is invertible ("Primitivity makes `I − P` invertible on the `π`-mean-zero subspace").
We also record the path identities for `MarkovGraph`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Matrix Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A real square matrix with nonnegative entries and row sums one. -/
def IsStochMat (P : Matrix V V ℝ) : Prop := (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

theorem isStochMat_one : IsStochMat (1 : Matrix V V ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> norm_num
  · simp [Matrix.one_apply]

theorem IsStochMat.mul {P Q : Matrix V V ℝ} (hP : IsStochMat P) (hQ : IsStochMat Q) :
    IsStochMat (P * Q) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2, mul_one]
    exact hP.2 i

theorem IsStochMat.pow {P : Matrix V V ℝ} (hP : IsStochMat P) (n : ℕ) : IsStochMat (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isStochMat_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

theorem IsStochMat.le_one {P : Matrix V V ℝ} (hP : IsStochMat P) (i j : V) : P i j ≤ 1 := by
  calc P i j ≤ ∑ k, P i k := Finset.single_le_sum (fun k _ => hP.1 i k) (Finset.mem_univ j)
    _ = 1 := hP.2 i

/-- Doeblin's contraction: if every entry of the stochastic matrix `A` is at least `ε`, then
`(Ax)_i − (Ax)_k ≤ (1 − ε)(M − m)` whenever `m ≤ x ≤ M`. -/
theorem doeblin_step {A : Matrix V V ℝ} (hA : IsStochMat A) {ε : ℝ} (hε : ∀ i j, ε ≤ A i j)
    (x : V → ℝ) {m M : ℝ} (hm : ∀ j, m ≤ x j) (hM : ∀ j, x j ≤ M) (i k : V) :
    (A *ᵥ x) i - (A *ᵥ x) k ≤ (1 - ε) * (M - m) := by
  set c : V → ℝ := fun j => min (A i j) (A k j) with hc
  have hc1 : ∀ j, c j ≤ A i j := fun j => min_le_left _ _
  have hc2 : ∀ j, c j ≤ A k j := fun j => min_le_right _ _
  have h0 : ∀ j, 0 ≤ c j := fun j => le_min (hA.1 i j) (hA.1 k j)
  have hcε : ε ≤ ∑ j, c j :=
    calc ε ≤ c i := le_min (hε i i) (hε k i)
      _ ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hmM : m ≤ M := (hm i).trans (hM i)
  have e1 : (A *ᵥ x) i = ∑ j, (A i j - c j) * x j + ∑ j, c j * x j := by
    simp only [Matrix.mulVec, dotProduct]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : (A *ᵥ x) k = ∑ j, (A k j - c j) * x j + ∑ j, c j * x j := by
    simp only [Matrix.mulVec, dotProduct]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∑ j, (A i j - c j) * x j ≤ ∑ j, (A i j - c j) * M :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (sub_nonneg.2 (hc1 j))
  have h2 : ∑ j, (A k j - c j) * m ≤ ∑ j, (A k j - c j) * x j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (sub_nonneg.2 (hc2 j))
  have h3 : ∑ j, (A i j - c j) * M = (1 - ∑ j, c j) * M := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hA.2 i]
  have h4 : ∑ j, (A k j - c j) * m = (1 - ∑ j, c j) * m := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hA.2 k]
  have h5 : (1 - ∑ j, c j) * M - (1 - ∑ j, c j) * m = (1 - ∑ j, c j) * (M - m) := by ring
  have h6 : (1 - ∑ j, c j) * (M - m) ≤ (1 - ε) * (M - m) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [e1, e2]
  linarith

/-- One Doeblin step for the columns of a stochastic product. -/
theorem stoch_osc_step {A P : Matrix V V ℝ} (hA : IsStochMat A) {ε : ℝ} (hε : ∀ i j, ε ≤ A i j)
    {b : ℝ} (hb : ∀ i k j, P i j - P k j ≤ b) : ∀ i k j, (A * P) i j - (A * P) k j ≤ (1 - ε) * b := by
  intro i k j
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  set x : V → ℝ := fun l => P l j with hx
  obtain ⟨l₁, -, hl₁⟩ := Finset.exists_max_image Finset.univ x hne
  obtain ⟨l₂, -, hl₂⟩ := Finset.exists_min_image Finset.univ x hne
  have hAx : ∀ i', (A * P) i' j = (A *ᵥ x) i' := fun i' => by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hx]
  rw [hAx, hAx]
  have hε1 : ε ≤ 1 := (hε i i).trans (hA.le_one i i)
  calc (A *ᵥ x) i - (A *ᵥ x) k ≤ (1 - ε) * (x l₁ - x l₂) :=
        doeblin_step hA hε x (fun l => hl₂ l (Finset.mem_univ l))
          (fun l => hl₁ l (Finset.mem_univ l)) i k
    _ ≤ (1 - ε) * b := mul_le_mul_of_nonneg_left (hb l₁ l₂ j) (by linarith)

/-- For a stochastic matrix with a positive power, the columns of `P^n` equalize
geometrically. -/
theorem primitive_osc {P : Matrix V V ℝ} (hP : IsStochMat P) (hprim : ∃ N : ℕ, ∀ i j, 0 < (P ^ N) i j) :
    ∃ c θ : ℝ, 0 ≤ c ∧ 0 < θ ∧ θ < 1 ∧ ∀ n i k j, |(P ^ n) i j - (P ^ n) k j| ≤ c * θ ^ n := by
  obtain ⟨N, hN⟩ := hprim
  -- a positive power with exponent `N₁ = N + 1 ≥ 1`
  have hN1 : ∀ i j, 0 < (P ^ (N + 1)) i j := by
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    have : ∃ k, 0 < P i k := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos (s := Finset.univ) fun k _ => h k
      rw [hP.2 i] at this; linarith
    obtain ⟨k, hk⟩ := this
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hP.1 i l) ((hP.pow N).1 l j))
      ⟨k, Finset.mem_univ k, mul_pos hk (hN k j)⟩
  set N₁ := N + 1 with hN₁
  have hN₁pos : 0 < N₁ := Nat.succ_pos N
  by_cases hV : IsEmpty V
  · exact ⟨0, 1 / 2, le_refl _, by norm_num, by norm_num, fun n i => isEmptyElim i⟩
  rw [not_isEmpty_iff] at hV
  obtain ⟨i₀⟩ := hV
  have hne : ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).Nonempty :=
    ⟨(i₀, i₀), by simp⟩
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image _ (fun p : V × V => (P ^ N₁) p.1 p.2) hne
  set ε : ℝ := min ((P ^ N₁) p₀.1 p₀.2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (hN1 _ _) (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hεle : ∀ i j, ε ≤ (P ^ N₁) i j := fun i j =>
    (min_le_left _ _).trans (hp₀ (i, j) (by simp))
  set q : ℝ := 1 - ε with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hq2 : 1 / 2 ≤ q := by linarith
  -- the oscillation bound `Φ(n, b)`
  have hstep : ∀ a : ℕ, ∀ b : ℝ, (∀ i k j, (P ^ a) i j - (P ^ a) k j ≤ b) →
      ∀ i k j, (P ^ (N₁ + a)) i j - (P ^ (N₁ + a)) k j ≤ q * b := by
    intro a b hb
    rw [pow_add]
    exact stoch_osc_step (hP.pow N₁) hεle hb
  have hbase : ∀ s : ℕ, ∀ i k j, (P ^ s) i j - (P ^ s) k j ≤ 1 := by
    intro s i k j
    have := (hP.pow s).le_one i j
    have := (hP.pow s).1 k j
    linarith
  have hind : ∀ t s : ℕ, ∀ i k j, (P ^ (N₁ * t + s)) i j - (P ^ (N₁ * t + s)) k j ≤ q ^ t := by
    intro t
    induction t with
    | zero => intro s; simpa using hbase s
    | succ t ih =>
        intro s
        have h := hstep (N₁ * t + s) (q ^ t) (ih s)
        have he : N₁ + (N₁ * t + s) = N₁ * (t + 1) + s := by ring
        rw [he] at h
        intro i k j
        calc _ ≤ q * q ^ t := h i k j
          _ = q ^ (t + 1) := by ring
  -- geometric form
  set θ : ℝ := q ^ ((1 : ℝ) / N₁) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hθN : θ ^ N₁ = q := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    field_simp
    simp
  refine ⟨2, θ, by norm_num, hθ0, hθ1, fun n i k j => ?_⟩
  have hn : N₁ * (n / N₁) + n % N₁ = n := Nat.div_add_mod n N₁
  have hbound : ∀ i k, (P ^ n) i j - (P ^ n) k j ≤ q ^ (n / N₁) := by
    intro i k
    have := hind (n / N₁) (n % N₁) i k j
    rwa [hn] at this
  have hgeo : q ^ (n / N₁) ≤ 2 * θ ^ n := by
    have hlt : n ≤ N₁ * (n / N₁) + N₁ := by
      have := Nat.lt_mul_div_succ n hN₁pos
      linarith
    have h1 : θ ^ (N₁ * (n / N₁) + N₁) ≤ θ ^ n := pow_le_pow_of_le_one hθ0.le hθ1.le hlt
    rw [pow_add, pow_mul, hθN] at h1
    have h2 : q ^ (n / N₁) * q ≤ θ ^ n := h1
    have h3 : q ^ (n / N₁) * (1 / 2) ≤ q ^ (n / N₁) * q :=
      mul_le_mul_of_nonneg_left hq2 (pow_nonneg hq0.le _)
    linarith
  rw [abs_sub_le_iff]
  exact ⟨(hbound i k).trans hgeo, (hbound k i).trans hgeo⟩

theorem le_zero_of_le_geometric {a C θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∀ n : ℕ, a ≤ C * θ ^ n) : a ≤ 0 := by
  have ht : Tendsto (fun n : ℕ => C * θ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C
  exact ge_of_tendsto' ht h

/-- Existence of a stationary probability row. -/
theorem exists_stationary {P : Matrix V V ℝ} (hP : IsStochMat P) {c θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hosc : ∀ n i k j, |(P ^ n) i j - (P ^ n) k j| ≤ c * θ ^ n) [Nonempty V] :
    ∃ π : V → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ ∀ j, ∑ i, π i * P i j = π j := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hdist : ∀ j n, dist ((P ^ n) i₀ j) ((P ^ (n + 1)) i₀ j) ≤ c * θ ^ n := by
    intro j n
    rw [Real.dist_eq, pow_succ', Matrix.mul_apply]
    have : (P ^ n) i₀ j - ∑ k, P i₀ k * (P ^ n) k j =
        ∑ k, P i₀ k * ((P ^ n) i₀ j - (P ^ n) k j) := by
      rw [Finset.sum_congr rfl fun k _ => mul_sub (P i₀ k) _ _, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hP.2 i₀, one_mul]
    rw [this]
    calc |∑ k, P i₀ k * ((P ^ n) i₀ j - (P ^ n) k j)|
        ≤ ∑ k, |P i₀ k * ((P ^ n) i₀ j - (P ^ n) k j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, P i₀ k * (c * θ ^ n) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (hP.1 i₀ k)]
          exact mul_le_mul_of_nonneg_left (hosc n i₀ k j) (hP.1 i₀ k)
      _ = c * θ ^ n := by rw [← Finset.sum_mul, hP.2 i₀, one_mul]
  have hcauchy : ∀ j, CauchySeq fun n => (P ^ n) i₀ j := fun j =>
    cauchySeq_of_le_geometric θ c hθ1 (hdist j)
  choose π hπ using fun j => cauchySeq_tendsto_of_complete (hcauchy j)
  refine ⟨π, fun j => ?_, ?_, fun j => ?_⟩
  · exact ge_of_tendsto' (hπ j) fun n => (hP.pow n).1 i₀ j
  · have h1 : Tendsto (fun n => ∑ j, (P ^ n) i₀ j) atTop (𝓝 (∑ j, π j)) :=
      tendsto_finset_sum _ fun j _ => hπ j
    have h2 : (fun n => ∑ j, (P ^ n) i₀ j) = fun _ => (1 : ℝ) := by
      funext n; exact (hP.pow n).2 i₀
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have h1 : Tendsto (fun n => ∑ i, (P ^ n) i₀ i * P i j) atTop (𝓝 (∑ i, π i * P i j)) :=
      tendsto_finset_sum _ fun i _ => (hπ i).mul_const _
    have h2 : (fun n => ∑ i, (P ^ n) i₀ i * P i j) = fun n => (P ^ (n + 1)) i₀ j := by
      funext n; rw [pow_succ, Matrix.mul_apply]
    rw [h2] at h1
    have h3 : Tendsto (fun n => (P ^ (n + 1)) i₀ j) atTop (𝓝 (π j)) :=
      (tendsto_add_atTop_iff_nat 1).2 (hπ j)
    exact tendsto_nhds_unique h1 h3

/-- A stationary probability row is stationary for every power. -/
theorem stationary_pow {P : Matrix V V ℝ} {π : V → ℝ} (hπP : ∀ j, ∑ i, π i * P i j = π j) :
    ∀ n j, ∑ i, π i * (P ^ n) i j = π j := by
  intro n
  induction n with
  | zero => intro j; simp [Matrix.one_apply]
  | succ n ih =>
      intro j
      simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
      exact hπP j

/-- Every row of `P^n` converges geometrically to any stationary probability row. -/
theorem stationary_conv {P : Matrix V V ℝ} {π : V → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) (hπP : ∀ j, ∑ i, π i * P i j = π j) {c θ : ℝ}
    (hosc : ∀ n i k j, |(P ^ n) i j - (P ^ n) k j| ≤ c * θ ^ n) :
    ∀ n k j, |(P ^ n) k j - π j| ≤ c * θ ^ n := by
  intro n k j
  have h : (P ^ n) k j - π j = ∑ i, π i * ((P ^ n) k j - (P ^ n) i j) := by
    rw [Finset.sum_congr rfl fun i _ => mul_sub (π i) _ _, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hπ1, one_mul, stationary_pow hπP n j]
  rw [h]
  calc |∑ i, π i * ((P ^ n) k j - (P ^ n) i j)|
      ≤ ∑ i, |π i * ((P ^ n) k j - (P ^ n) i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, π i * (c * θ ^ n) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hπ0 i)]
        exact mul_le_mul_of_nonneg_left (hosc n k i j) (hπ0 i)
    _ = c * θ ^ n := by rw [← Finset.sum_mul, hπ1, one_mul]

/-- A stationary probability row of a matrix with a positive power is positive. -/
theorem stationary_pos {P : Matrix V V ℝ} (hP : IsStochMat P) {π : V → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) (hπP : ∀ j, ∑ i, π i * P i j = π j) {N : ℕ}
    (hN : ∀ i j, 0 < (P ^ N) i j) : ∀ j, 0 < π j := by
  intro j
  rw [← stationary_pow hπP N j]
  have : ∃ i, 0 < π i := by
    by_contra h
    push Not at h
    have : ∑ i, π i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  obtain ⟨i, hi⟩ := this
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hπ0 l) ((hP.pow N).1 l j))
    ⟨i, Finset.mem_univ i, mul_pos hi (hN i j)⟩

/-- The fundamental matrix `I − P + 1π` is invertible. -/
theorem det_fundamental_ne_zero {P : Matrix V V ℝ} (hP : IsStochMat P) {π : V → ℝ}
    (hπ1 : ∑ i, π i = 1) (hπP : ∀ j, ∑ i, π i * P i j = π j) {c θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hconv : ∀ n k j, |(P ^ n) k j - π j| ≤ c * θ ^ n) :
    (1 - P + vecMulVec (fun _ => (1 : ℝ)) π).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hcomp : ∀ i, x i - (P *ᵥ x) i + π ⬝ᵥ x = 0 := by
    intro i
    have := congrFun hx i
    simpa [Matrix.sub_mulVec, Matrix.add_mulVec, vecMulVec_mulVec, Matrix.one_mulVec] using this
  -- `π ⬝ x = 0`
  have hπx : π ⬝ᵥ x = 0 := by
    have hsum : ∑ i, π i * (x i - (P *ᵥ x) i + π ⬝ᵥ x) = 0 := by
      simp [hcomp]
    have hPx : ∑ i, π i * (P *ᵥ x) i = π ⬝ᵥ x := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← hπP j, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have : ∑ i, π i * (x i - (P *ᵥ x) i + π ⬝ᵥ x) =
        π ⬝ᵥ x - ∑ i, π i * (P *ᵥ x) i + (π ⬝ᵥ x) * ∑ i, π i := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct]
      rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hPx, hπ1] at hsum
    linarith
  have hfix : P *ᵥ x = x := by
    funext i; have := hcomp i; rw [hπx] at this; linarith
  have hfixn : ∀ n, (P ^ n) *ᵥ x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hfix, ih]
  apply hx0
  funext k
  have hk : ∀ n : ℕ, |x k| ≤ (c * ∑ j, |x j|) * θ ^ n := by
    intro n
    have h1 : x k = ∑ j, ((P ^ n) k j - π j) * x j := by
      have h2 : x k = ((P ^ n) *ᵥ x) k := by rw [hfixn n]
      rw [h2]
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      have : ∑ j, π j * x j = 0 := hπx
      rw [this, sub_zero]
    rw [h1]
    calc |∑ j, ((P ^ n) k j - π j) * x j| ≤ ∑ j, |((P ^ n) k j - π j) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, c * θ ^ n * |x j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hconv n k j) (abs_nonneg _)
      _ = (c * ∑ j, |x j|) * θ ^ n := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have := le_zero_of_le_geometric hθ0 hθ1 hk
  have h0 := abs_nonneg (x k)
  simpa using abs_eq_zero.1 (le_antisymm this h0)

/-! ### The graph -/

namespace MarkovGraph

variable {E : Type} [Fintype E] (G : MarkovGraph V E)

theorem sum_edges_fiber {M : Type} [AddCommMonoid M] (i : V) (f : E → M) :
    ∑ j, ∑ e ∈ Finset.univ.filter (fun e => G.src e = i ∧ G.tgt e = j), f e =
      ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), f e := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun e => G.src e = i) G.tgt f]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_filter]

theorem sum_edges_fiber' {M : Type} [AddCommMonoid M] (i : V) (f : E → V → M) :
    ∑ j, ∑ e ∈ Finset.univ.filter (fun e => G.src e = i ∧ G.tgt e = j), f e j =
      ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), f e (G.tgt e) := by
  rw [← G.sum_edges_fiber i fun e => f e (G.tgt e)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.1 he).2.2]

theorem mat_nonneg (i j : V) : 0 ≤ G.mat i j :=
  Finset.sum_nonneg fun e _ => (G.prob_pos e).le

theorem isStochMat_mat : IsStochMat G.mat :=
  ⟨G.mat_nonneg, fun i => by
    unfold mat; rw [G.sum_edges_fiber i G.prob]; exact G.row_sum i⟩

theorem chainWeight_nonneg : ∀ (i : V) (w : List E), 0 ≤ G.chainWeight i w
  | _, [] => by simp [chainWeight]
  | i, e :: w => by
      simp only [chainWeight]
      split_ifs
      · exact mul_nonneg (G.prob_pos e).le (chainWeight_nonneg _ w)
      · exact le_refl 0

/-- The sum over consecutive edge paths of length `n + 1`, split at the first edge. -/
theorem sum_fin_succ {M : Type} [AddCommMonoid M] (n : ℕ) (F : List E → M) :
    ∑ w : Fin (n + 1) → E, F (List.ofFn w) = ∑ e : E, ∑ w : Fin n → E, F (e :: List.ofFn w) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => E).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun w _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

theorem sum_chainWeight (n : ℕ) : ∀ i, ∑ w : Fin n → E, G.chainWeight i (List.ofFn w) = 1 := by
  induction n with
  | zero => intro i; simp [chainWeight]
  | succ n ih =>
      intro i
      rw [sum_fin_succ n (G.chainWeight i)]
      have : ∀ e : E, ∑ w : Fin n → E, G.chainWeight i (e :: List.ofFn w) =
          if G.src e = i then G.prob e else 0 := by
        intro e
        simp only [chainWeight]
        split_ifs
        · rw [← Finset.mul_sum, ih, mul_one]
        · simp
      rw [Finset.sum_congr rfl fun e _ => this e, ← Finset.sum_filter]
      exact G.row_sum i

end MarkovGraph

end GelfondSarnak.LocalLaws
