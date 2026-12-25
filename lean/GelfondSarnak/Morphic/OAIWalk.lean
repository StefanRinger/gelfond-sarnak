import GelfondSarnak.MorphicInputs.OAIHighTrace

/-!
# Walk operators on a block: path expansion and the singular-value moment

OAI Section 17.1 ("Averaging the singular-value moment"). For a block `I ⊆ ℤ` and coefficients
`μ(x, d)` supported on edges `x → x + hd` inside `I`, the directed matrix `M` acts by
`(M f)(x) = ∑_{d∈D} μ(x, d) f(x + hd)` and its adjoint by
`(M^* f)(y) = ∑_{d∈D} conj μ(y − hd, d) f(y − hd)`. The preprint uses
`‖M‖^ℓ ≤ Tr((M^*M)^m)`, `ℓ = 2m`. We prove the vector form
`‖M f‖^{2m} ≤ ‖f‖^{2m} ∑_{x∈I} ‖w_m δ_x‖²` without the spectral theorem:

* `walkComp_eq`: a composite of step operators is a sum over label sequences (path expansion);
* `ip_stepOp_fwd`: adjointness of `M` and `M^*` on the block;
* `ip_alt_shift`: for the alternating words `w_j = ⋯ M^* M f`, `⟨w_j, w_{k+1}⟩ = ⟨w_{j+1}, w_k⟩`
  when `j ≡ k + 1 (mod 2)`; hence `‖w_j‖² ≤ ‖w_{j−1}‖ ‖w_{j+1}‖` (log-convexity) and
  `‖w_m δ_x‖² = Re ⟨w_{2m} δ_x, δ_x⟩`;
* `nrm2_fwd_pow_le`: `‖Mf‖^{2m} ≤ ‖f‖^{2m} · Re ∑_{x∈I} (w_{2m} δ_x)(x)`, and the right-hand
  trace is a sum over closed alternating lines (`trace_eq_lines`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

variable {D : Finset ℕ} {h : ℕ}

/-! ### Offsets -/

theorem lineOffset_zero' {n : ℕ} (ε : Fin n → Bool) (e : Fin n → D) :
    lineOffset h ε e 0 = 0 := by
  simp [lineOffset]

theorem lineOffset_cons_succ {n : ℕ} (s : Bool) (σ : Fin n → Bool) (d : D) (e : Fin n → D)
    (j : ℕ) :
    lineOffset h (Fin.cons s σ : Fin (n + 1) → Bool) (Fin.cons d e : Fin (n + 1) → D) (j + 1) =
      oaiSgn s * h * (d : ℕ) + lineOffset h σ e j := by
  simp only [lineOffset, Finset.sum_filter, Fin.sum_univ_succ, lineStep, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  simp

/-! ### Composite step operators -/

/-- The step operator `(S f)(x) = ∑_{d∈D} c(x, d) f(x ± hd)`. -/
def stepOp (D : Finset ℕ) (h : ℕ) (s : Bool) (c : ℤ → ℕ → ℂ) (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  ∑ d ∈ D, c x d * f (x + oaiSgn s * h * d)

/-- A composite of step operators, the outermost (acting first along the path) first. -/
def walkComp (D : Finset ℕ) (h : ℕ) :
    (n : ℕ) → (Fin n → Bool) → (Fin n → ℤ → ℕ → ℂ) → (ℤ → ℂ) → ℤ → ℂ
  | 0, _, _, f => f
  | n + 1, σ, c, f =>
      stepOp D h (σ 0) (c 0) (walkComp D h n (Fin.tail σ) (Fin.tail c) f)

/-- Path expansion of a composite of step operators. -/
theorem walkComp_eq (n : ℕ) : ∀ (σ : Fin n → Bool) (c : Fin n → ℤ → ℕ → ℂ) (f : ℤ → ℂ)
    (x : ℤ), walkComp D h n σ c f x = ∑ e : Fin n → D,
      (∏ i : Fin n, c i (x + lineOffset h σ e i) (e i)) * f (x + lineOffset h σ e n) := by
  induction n with
  | zero =>
    intro σ c f x
    simp [walkComp, lineOffset]
  | succ n ih =>
    intro σ c f x
    obtain ⟨s, σ', rfl⟩ : ∃ s σ', σ = (Fin.cons s σ' : Fin (n + 1) → Bool) :=
      ⟨σ 0, Fin.tail σ, (Fin.cons_self_tail σ).symm⟩
    obtain ⟨c₀, c', rfl⟩ : ∃ c₀ c', c = (Fin.cons c₀ c' : Fin (n + 1) → ℤ → ℕ → ℂ) :=
      ⟨c 0, Fin.tail c, (Fin.cons_self_tail c).symm⟩
    simp only [walkComp, stepOp, Fin.cons_zero, Fin.tail_cons]
    rw [← Finset.sum_coe_sort D]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => (D : Type))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Fin.val_succ, lineOffset_zero', lineOffset_cons_succ, add_zero, add_assoc]
    ring

/-! ### The block inner product and adjointness -/

/-- The inner product `⟨f, g⟩_I = ∑_{x∈I} conj(f x) g(x)` on a block. -/
def blockIp (I : Finset ℤ) (f g : ℤ → ℂ) : ℂ := ∑ x ∈ I, conj (f x) * g x

/-- The squared norm `‖f‖_I² = ∑_{x∈I} ‖f x‖²`. -/
def blockNrm2 (I : Finset ℤ) (f : ℤ → ℂ) : ℝ := ∑ x ∈ I, ‖f x‖ ^ 2

theorem blockIp_self (I : Finset ℤ) (f : ℤ → ℂ) : blockIp I f f = (blockNrm2 I f : ℂ) := by
  simp only [blockIp, blockNrm2, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem blockIp_conj (I : Finset ℤ) (f g : ℤ → ℂ) : conj (blockIp I f g) = blockIp I g f := by
  simp only [blockIp, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem blockNrm2_nonneg (I : Finset ℤ) (f : ℤ → ℂ) : 0 ≤ blockNrm2 I f :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Cauchy–Schwarz on a block. -/
theorem norm_blockIp_le (I : Finset ℤ) (f g : ℤ → ℂ) :
    ‖blockIp I f g‖ ≤ Real.sqrt (blockNrm2 I f) * Real.sqrt (blockNrm2 I g) := by
  have h1 : ‖blockIp I f g‖ ≤ ∑ x ∈ I, ‖f x‖ * ‖g x‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_conj]
  refine h1.trans ?_
  rw [← Real.sqrt_mul (blockNrm2_nonneg I f)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  simpa [blockNrm2] using Finset.sum_mul_sq_le_sq_mul_sq I (fun x => ‖f x‖) (fun x => ‖g x‖)

/-- The adjoint coefficients `μ^*(y, d) = conj μ(y − hd, d)`. -/
def adjCoef (h : ℕ) (μ : ℤ → ℕ → ℂ) (y : ℤ) (d : ℕ) : ℂ := conj (μ (y - h * d) d)

/-- Coefficients supported on edges inside the block. -/
def BlockSupported (I : Finset ℤ) (h : ℕ) (μ : ℤ → ℕ → ℂ) : Prop :=
  ∀ x d, μ x d ≠ 0 → x ∈ I ∧ x + h * d ∈ I

/-- Adjointness: `⟨f, M g⟩_I = ⟨M^* f, g⟩_I`. -/
theorem ip_stepOp_fwd {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ)
    (f g : ℤ → ℂ) :
    blockIp I f (stepOp D h true μ g) = blockIp I (stepOp D h false (adjCoef h μ) f) g := by
  simp only [blockIp, stepOp, adjCoef, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hs : oaiSgn true = 1 := rfl
  have hs' : oaiSgn false = -1 := rfl
  simp only [hs, hs']
  set φ : ℤ → ℂ := fun x => conj (f x) * (μ x d * g (x + h * d)) with hφ
  have hL : ∀ x ∈ I, conj (f x) * (μ x d * g (x + 1 * h * d)) = φ x := fun x _ => by
    simp [hφ]
  have hR : ∀ y ∈ I, μ (y - h * d) d * conj (f (y + -1 * h * d)) * g y = φ (y - h * d) := by
    intro y _
    simp only [hφ, show y + -1 * (h : ℤ) * d = y - h * d by ring, sub_add_cancel]; ring
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  -- both sides are the sum of `φ` over `I ∩ (I − hd)`
  have hsupp : ∀ x, φ x ≠ 0 → x ∈ I ∧ x + h * d ∈ I := by
    intro x hx
    refine hμ x d ?_
    intro h0; apply hx; simp [hφ, h0]
  set I' : Finset ℤ := I.image fun y => y - h * d with hI'
  have hR' : ∑ y ∈ I, φ (y - h * d) = ∑ x ∈ I', φ x := by
    rw [hI', Finset.sum_image]
    intro a _ b _ hab; simpa using hab
  rw [hR']
  have hmem : ∀ x : ℤ, x + h * d ∈ I → x ∈ I' := fun x hx =>
    Finset.mem_image.2 ⟨x + h * d, hx, by ring⟩
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := I) (s₂ := I')),
    ← Finset.sum_subset (Finset.inter_subset_right (s₁ := I) (s₂ := I'))]
  · intro x hx hx'
    by_contra hne
    exact hx' (Finset.mem_inter.2 ⟨(hsupp x hne).1, hx⟩)
  · intro x hx hx'
    by_contra hne
    exact hx' (Finset.mem_inter.2 ⟨hx, hmem x (hsupp x hne).2⟩)

/-- Adjointness in the other direction: `⟨f, M^* g⟩_I = ⟨M f, g⟩_I`. -/
theorem ip_stepOp_bwd {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ)
    (f g : ℤ → ℂ) :
    blockIp I f (stepOp D h false (adjCoef h μ) g) = blockIp I (stepOp D h true μ f) g := by
  rw [← blockIp_conj, ← ip_stepOp_fwd hμ, blockIp_conj]

/-! ### Alternating words -/

theorem lineOffset_succ {n : ℕ} (σ : Fin n → Bool) (e : Fin n → D) (j : ℕ) (hj : j < n) :
    lineOffset h σ e (j + 1) = lineOffset h σ e j + lineStep h σ e ⟨j, hj⟩ := by
  simp only [lineOffset]
  have hs : Finset.univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- The sign of the `k`-th factor `O_k`: `M` (forward) for odd `k`, `M^*` for even `k`. -/
def altSgn (k : ℕ) : Bool := decide (Odd k)

/-- The coefficients of `O_k`. -/
def altCoef (h : ℕ) (μ : ℤ → ℕ → ℂ) (k : ℕ) : ℤ → ℕ → ℂ :=
  if Odd k then μ else adjCoef h μ

/-- The factor `O_k` (`O_1 = M`, `O_2 = M^*`, ...). -/
def altOp (D : Finset ℕ) (h : ℕ) (μ : ℤ → ℕ → ℂ) (k : ℕ) : (ℤ → ℂ) → ℤ → ℂ :=
  stepOp D h (altSgn k) (altCoef h μ k)

/-- The sign pattern `σ_i = altSgn(n − i)` of an alternating word of length `n`. -/
def altLine (n : ℕ) : Fin n → Bool := fun i => altSgn (n - (i : ℕ))

/-- The alternating words `w_n f = O_n (O_{n−1} (⋯ O_1 f))`. -/
def altWord (D : Finset ℕ) (h : ℕ) (μ : ℤ → ℕ → ℂ) (n : ℕ) (f : ℤ → ℂ) : ℤ → ℂ :=
  walkComp D h n (altLine n) (fun i => altCoef h μ (n - i)) f

theorem altWord_zero (μ : ℤ → ℕ → ℂ) (f : ℤ → ℂ) : altWord D h μ 0 f = f := rfl

theorem altWord_succ (μ : ℤ → ℕ → ℂ) (n : ℕ) (f : ℤ → ℂ) :
    altWord D h μ (n + 1) f = altOp D h μ (n + 1) (altWord D h μ n f) := by
  simp only [altWord, walkComp, altOp, altLine, Fin.val_zero, Nat.sub_zero]
  congr 2
  · funext i; simp [Fin.tail, altLine]
  · funext i; simp [Fin.tail]

theorem altOp_adj {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ) (k : ℕ)
    (a b : ℤ → ℂ) :
    blockIp I a (altOp D h μ (k + 1) b) = blockIp I (altOp D h μ (k + 2) a) b := by
  rcases Nat.even_or_odd k with hk | hk
  · have h1 : Odd (k + 1) := hk.add_one
    have h2 : ¬ Odd (k + 2) := by
      rw [Nat.not_odd_iff_even]; exact hk.add (by decide)
    simp only [altOp, altSgn, altCoef, h1, h2, ite_true, ite_false, decide_true, decide_false]
    exact ip_stepOp_fwd hμ a b
  · have h1 : ¬ Odd (k + 1) := by rw [Nat.not_odd_iff_even]; exact hk.add_one
    have h2 : Odd (k + 2) := hk.add_even (by decide)
    simp only [altOp, altSgn, altCoef, h1, h2, ite_true, ite_false, decide_true, decide_false]
    exact ip_stepOp_bwd hμ a b

theorem altOp_parity (μ : ℤ → ℕ → ℂ) {j k : ℕ} (hjk : (j + k) % 2 = 1) :
    altOp D h μ (k + 2) = altOp D h μ (j + 1) := by
  have : (Odd (k + 2) ↔ Odd (j + 1)) := by
    simp only [Nat.odd_iff]; omega
  simp only [altOp, altSgn, altCoef, this]

/-- `⟨w_j, w_{k+1}⟩ = ⟨w_{j+1}, w_k⟩` for `j + k` odd. -/
theorem ip_altWord_shift {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ)
    (f : ℤ → ℂ) {j k : ℕ} (hjk : (j + k) % 2 = 1) :
    blockIp I (altWord D h μ j f) (altWord D h μ (k + 1) f) =
      blockIp I (altWord D h μ (j + 1) f) (altWord D h μ k f) := by
  rw [altWord_succ, altOp_adj hμ, altOp_parity μ hjk, ← altWord_succ]

theorem ip_altWord_mid {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ)
    (f : ℤ → ℂ) (m : ℕ) : ∀ i ≤ m,
    blockIp I (altWord D h μ m f) (altWord D h μ m f) =
      blockIp I (altWord D h μ (m + i) f) (altWord D h μ (m - i) f) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [ih (by omega)]
    have e : m - i = (m - (i + 1)) + 1 := by omega
    rw [e, ip_altWord_shift hμ f (by omega)]
    congr 2

/-- Log-convexity: `a_1^m ≤ a_0^{m−1} a_m` for a nonnegative sequence with
`a_j² ≤ a_{j−1} a_{j+1}`. -/
theorem logconvex_pow_le (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hc : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) (m : ℕ) (hm : 1 ≤ m) :
    a 1 ^ m ≤ a 0 ^ (m - 1) * a m := by
  rcases (ha 0).eq_or_lt with h0 | h0
  · have : a 1 = 0 := by
      have := hc 0; rw [← h0, zero_mul] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (by positivity))
    rw [this, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (ha 0) _) (ha m)
  rcases (ha 1).eq_or_lt with h1 | h1
  · rw [← h1, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (ha 0) _) (ha m)
  set r := a 1 / a 0 with hr
  have hr0 : 0 < r := div_pos h1 h0
  have key : ∀ j, r ^ j * a 0 ≤ a j ∧ r * a j ≤ a (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨by simp, by rw [hr, div_mul_cancel₀ _ h0.ne']⟩
    | succ j ih =>
      have hpos : 0 < a j := lt_of_lt_of_le (by positivity) ih.1
      refine ⟨?_, ?_⟩
      · calc r ^ (j + 1) * a 0 = r * (r ^ j * a 0) := by ring
          _ ≤ r * a j := mul_le_mul_of_nonneg_left ih.1 hr0.le
          _ ≤ a (j + 1) := ih.2
      · have h2 := hc j
        have h3 : r * a (j + 1) * a j ≤ a j * a (j + 2) := by
          calc r * a (j + 1) * a j = (r * a j) * a (j + 1) := by ring
            _ ≤ a (j + 1) * a (j + 1) := mul_le_mul_of_nonneg_right ih.2 (ha _)
            _ = a (j + 1) ^ 2 := by ring
            _ ≤ a j * a (j + 2) := h2
        have : r * a (j + 1) * a j ≤ a (j + 2) * a j := by linarith
        exact le_of_mul_le_mul_right this hpos
  have hm' := (key m).1
  have e : a 1 ^ m = r ^ m * a 0 ^ m := by rw [hr, div_pow]; field_simp
  rw [e]
  calc r ^ m * a 0 ^ m = a 0 ^ (m - 1) * (r ^ m * a 0) := by
        rw [show a 0 ^ m = a 0 ^ (m - 1) * a 0 by rw [← pow_succ]; congr 1; omega]; ring
    _ ≤ a 0 ^ (m - 1) * a m := mul_le_mul_of_nonneg_left hm' (pow_nonneg h0.le _)

/-- `‖w_j‖² ≤ ‖w_{j−1}‖ ‖w_{j+1}‖` (in squared-norm form). -/
theorem altWord_logconvex {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ)
    (f : ℤ → ℂ) (j : ℕ) :
    Real.sqrt (blockNrm2 I (altWord D h μ (j + 1) f)) ^ 2 ≤
      Real.sqrt (blockNrm2 I (altWord D h μ j f)) *
        Real.sqrt (blockNrm2 I (altWord D h μ (j + 2) f)) := by
  rw [Real.sq_sqrt (blockNrm2_nonneg _ _)]
  have e := ip_altWord_shift (D := D) hμ f (j := j + 1) (k := j) (by omega)
  rw [blockIp_self] at e
  have := norm_blockIp_le I (altWord D h μ (j + 2) f) (altWord D h μ j f)
  rw [← e, Complex.norm_real, Real.norm_of_nonneg (blockNrm2_nonneg _ _)] at this
  linarith

/-- Coefficients of each factor are supported inside the block, with endpoint in the block. -/
theorem altCoef_support {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ) (k : ℕ)
    (u : ℤ) (d : ℕ) (hne : altCoef h μ k u d ≠ 0) :
    u ∈ I ∧ u + oaiSgn (altSgn k) * h * d ∈ I := by
  by_cases hk : Odd k
  · simp only [altCoef, altSgn, hk, ite_true, decide_true] at hne ⊢
    have := hμ u d hne
    exact ⟨this.1, by simpa [oaiSgn] using this.2⟩
  · simp only [altCoef, altSgn, hk, ite_false, decide_false, adjCoef] at hne ⊢
    have hne' : μ (u - h * d) d ≠ 0 := fun h0 => hne (by simp [h0])
    have := hμ (u - h * d) d hne'
    refine ⟨by simpa using this.2, ?_⟩
    simpa [oaiSgn, sub_eq_add_neg] using this.1

/-- The point mass `δ_x`. -/
def ptMass (x : ℤ) : ℤ → ℂ := fun y => if y = x then 1 else 0

/-- Linearity of the alternating words on the block: `w_n f = ∑_{x∈I} f(x) w_n δ_x`. -/
theorem altWord_linear {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ) (n : ℕ)
    (hn : 1 ≤ n) (f : ℤ → ℂ) (y : ℤ) :
    altWord D h μ n f y = ∑ x ∈ I, f x * altWord D h μ n (ptMass x) y := by
  simp only [altWord, walkComp_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  set P := ∏ i : Fin n, altCoef h μ (n - (i : ℕ)) (y + lineOffset h (altLine n) e i) (e i)
    with hP
  set z := y + lineOffset h (altLine n) e n with hz
  by_cases h0 : P = 0
  · simp [h0]
  have hzI : z ∈ I := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hlast := Finset.prod_ne_zero_iff.1 h0 (Fin.last n') (Finset.mem_univ _)
    have := (altCoef_support hμ _ _ _ hlast).2
    rw [hz, lineOffset_succ _ _ n' (by omega)]
    simp only [Fin.val_last, lineStep, altLine] at this ⊢
    convert this using 1
    simp only [Fin.last]; ring
  simp only [ptMass]
  rw [Finset.sum_eq_single z]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h'; exact absurd hzI h'

/-- Frobenius bound: `‖w_n f‖² ≤ ‖f‖² ∑_{x∈I} ‖w_n δ_x‖²`. -/
theorem nrm2_altWord_le {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ) (n : ℕ)
    (hn : 1 ≤ n) (f : ℤ → ℂ) :
    blockNrm2 I (altWord D h μ n f) ≤
      blockNrm2 I f * ∑ x ∈ I, blockNrm2 I (altWord D h μ n (ptMass x)) := by
  have hpt : ∀ y, ‖altWord D h μ n f y‖ ^ 2 ≤
      (∑ x ∈ I, ‖f x‖ ^ 2) * ∑ x ∈ I, ‖altWord D h μ n (ptMass x) y‖ ^ 2 := by
    intro y
    rw [altWord_linear hμ n hn f y]
    have h1 : ‖∑ x ∈ I, f x * altWord D h μ n (ptMass x) y‖ ≤
        ∑ x ∈ I, ‖f x‖ * ‖altWord D h μ n (ptMass x) y‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
    calc ‖∑ x ∈ I, f x * altWord D h μ n (ptMass x) y‖ ^ 2
        ≤ (∑ x ∈ I, ‖f x‖ * ‖altWord D h μ n (ptMass x) y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq I _ _
  calc blockNrm2 I (altWord D h μ n f)
      ≤ ∑ y ∈ I, (∑ x ∈ I, ‖f x‖ ^ 2) * ∑ x ∈ I, ‖altWord D h μ n (ptMass x) y‖ ^ 2 :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = blockNrm2 I f * ∑ x ∈ I, blockNrm2 I (altWord D h μ n (ptMass x)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; rfl

theorem blockIp_ptMass {I : Finset ℤ} {x : ℤ} (hx : x ∈ I) (g : ℤ → ℂ) :
    blockIp I g (ptMass x) = conj (g x) := by
  simp only [blockIp, ptMass, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' I x]; simp [hx]

/-- The trace `∑_{x∈I} ‖w_m δ_x‖² = Re ∑_{x∈I} (w_{2m} δ_x)(x)`. -/
theorem trace_eq {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ) (m : ℕ) :
    ∑ x ∈ I, blockNrm2 I (altWord D h μ m (ptMass x)) =
      (∑ x ∈ I, altWord D h μ (2 * m) (ptMass x) x).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have e := ip_altWord_mid (D := D) hμ (ptMass x) m m le_rfl
  rw [blockIp_self, Nat.sub_self, altWord_zero, blockIp_ptMass hx,
    show m + m = 2 * m by ring] at e
  have := congrArg Complex.re e
  rw [Complex.ofReal_re, Complex.conj_re] at this
  exact this

/-- The singular-value moment: `‖M f‖^{2m} ≤ ‖f‖^{2m} · Re ∑_{x∈I} (w_{2m} δ_x)(x)`. -/
theorem nrm2_fwd_pow_le {I : Finset ℤ} {μ : ℤ → ℕ → ℂ} (hμ : BlockSupported I h μ) (m : ℕ)
    (hm : 1 ≤ m) (f : ℤ → ℂ) :
    blockNrm2 I (stepOp D h true μ f) ^ m ≤
      blockNrm2 I f ^ m * (∑ x ∈ I, altWord D h μ (2 * m) (ptMass x) x).re := by
  set a : ℕ → ℝ := fun j => Real.sqrt (blockNrm2 I (altWord D h μ j f)) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => Real.sqrt_nonneg _
  have hlc := logconvex_pow_le a ha0 (fun j => altWord_logconvex hμ f j) m hm
  have hsq : ∀ j, a j ^ 2 = blockNrm2 I (altWord D h μ j f) := fun j =>
    Real.sq_sqrt (blockNrm2_nonneg _ _)
  have h1 : altWord D h μ 1 f = stepOp D h true μ f := by
    rw [altWord_succ, altWord_zero]; simp [altOp, altSgn, altCoef]
  have hfro := nrm2_altWord_le (D := D) hμ m hm f
  have hTr : 0 ≤ (∑ x ∈ I, altWord D h μ (2 * m) (ptMass x) x).re := by
    rw [← trace_eq hμ m]; exact Finset.sum_nonneg fun _ _ => blockNrm2_nonneg _ _
  rw [trace_eq hμ m] at hfro
  set Tr := (∑ x ∈ I, altWord D h μ (2 * m) (ptMass x) x).re
  have e1 : blockNrm2 I (stepOp D h true μ f) ^ m = (a 1 ^ m) ^ 2 := by
    rw [← h1, ← hsq 1, ← pow_mul, ← pow_mul, mul_comm]
  have e0 : blockNrm2 I f ^ m = a 0 ^ (2 * m) := by
    rw [← altWord_zero (D := D) (h := h) μ f, ← hsq 0, ← pow_mul]
  rw [e1, e0]
  calc (a 1 ^ m) ^ 2 ≤ (a 0 ^ (m - 1) * a m) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (ha0 1) _) hlc 2
    _ = a 0 ^ (2 * (m - 1)) * a m ^ 2 := by ring
    _ ≤ a 0 ^ (2 * (m - 1)) * (a 0 ^ 2 * Tr) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (ha0 0) _)
        rw [hsq, hsq]; simpa [altWord_zero] using hfro
    _ = a 0 ^ (2 * m) * Tr := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega

end

end GelfondSarnak.Morphic
