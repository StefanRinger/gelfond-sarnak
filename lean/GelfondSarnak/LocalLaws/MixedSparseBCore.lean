import GelfondSarnak.LocalLaws.MixedSparseInterface

/-!
# Mixed laws: the counting side of Lemma `cllt:sparse`, abstract core

Paper, proof of Lemma `cllt:sparse` (`appendices/pisot-laws.tex`), the parts after eqs.
`cllt:jointheight` and `cllt:jointbaker`: sorting by heights (factor `t!`), the compulsory cluster,
the cost of the remaining heights, eq. `cllt:jointcount`, and the final count.

Everything here is abstract: modes are elements of a type `α` with a frequency `lam`, a height
`hgt` and a nonnegative weight `ω`; the two analytic inputs (`cllt:jointheight` and
`cllt:jointbaker`) are hypotheses of the context `SparseCtx`. The concrete instance for
`MixedMode` is built in `MixedSparseB.lean`.

Deviations in the proof (not in the statement):
* `cllt:jointcount` is proved in the form `(Q)^a` with `Q ≍ √L (log L)^{13}` instead of
  `(C (log L)^{15})^a L^{⌊a/2⌋}`; this is the same bound up to the polylogarithmic factor.
* the cluster recursion is run with `ρ = 4 + K`, `K = C (log L)^κ` (the `(log L)^κ` version of
  `cllt:jointbaker`, see `MixedSparseInterface.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open scoped BigOperators
open Classical

namespace SparseB

variable {α : Type*}

/-! ## Sums over lists of a given length -/

/-- The sum of `f` over all lists of length `n` with entries in `M`. -/
def lsum (M : Finset α) : ℕ → (List α → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => ∑ a ∈ M, lsum M n (fun l => f (a :: l))

theorem lsum_zero (M : Finset α) (f : List α → ℝ) : lsum M 0 f = f [] := rfl

theorem lsum_succ (M : Finset α) (n : ℕ) (f : List α → ℝ) :
    lsum M (n + 1) f = ∑ a ∈ M, lsum M n (fun l => f (a :: l)) := rfl

theorem lsum_le_lsum (M : Finset α) :
    ∀ (n : ℕ) (f g : List α → ℝ),
      (∀ l : List α, l.length = n → (∀ x ∈ l, x ∈ M) → f l ≤ g l) → lsum M n f ≤ lsum M n g
  | 0, f, g, h => h [] rfl (by simp)
  | n + 1, f, g, h => by
    rw [lsum_succ, lsum_succ]
    refine Finset.sum_le_sum fun a ha => lsum_le_lsum M n _ _ fun l hl hM => ?_
    refine h (a :: l) (by simp [hl]) ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact hM x hx

theorem lsum_congr (M : Finset α) (n : ℕ) (f g : List α → ℝ)
    (h : ∀ l : List α, l.length = n → (∀ x ∈ l, x ∈ M) → f l = g l) :
    lsum M n f = lsum M n g :=
  le_antisymm (lsum_le_lsum M n f g fun l hl hM => (h l hl hM).le)
    (lsum_le_lsum M n g f fun l hl hM => (h l hl hM).ge)

theorem lsum_const_mul (M : Finset α) :
    ∀ (n : ℕ) (c : ℝ) (f : List α → ℝ), lsum M n (fun l => c * f l) = c * lsum M n f
  | 0, c, f => rfl
  | n + 1, c, f => by
    rw [lsum_succ, lsum_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => lsum_const_mul M n c _

theorem lsum_mul_const (M : Finset α) (n : ℕ) (c : ℝ) (f : List α → ℝ) :
    lsum M n (fun l => f l * c) = lsum M n f * c := by
  rw [mul_comm, ← lsum_const_mul]
  simp_rw [mul_comm c]

theorem lsum_zero_fun (M : Finset α) : ∀ n : ℕ, lsum M n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    rw [lsum_succ]
    simp [lsum_zero_fun M n]

theorem lsum_nonneg (M : Finset α) (n : ℕ) (f : List α → ℝ)
    (h : ∀ l : List α, l.length = n → (∀ x ∈ l, x ∈ M) → 0 ≤ f l) : 0 ≤ lsum M n f := by
  rw [← lsum_zero_fun M n]
  exact lsum_le_lsum M n _ _ h

theorem lsum_finset_sum {ι : Type*} (M : Finset α) (s : Finset ι) :
    ∀ (n : ℕ) (f : ι → List α → ℝ), lsum M n (fun l => ∑ k ∈ s, f k l) = ∑ k ∈ s, lsum M n (f k)
  | 0, f => rfl
  | n + 1, f => by
    rw [lsum_succ]
    simp_rw [lsum_finset_sum M s n, lsum_succ]
    exact Finset.sum_comm

theorem lsum_append (M : Finset α) :
    ∀ (k m : ℕ) (f : List α → ℝ),
      lsum M (k + m) f = lsum M k (fun p => lsum M m (fun s => f (p ++ s)))
  | 0, m, f => by
    rw [Nat.zero_add, lsum_zero]
    rfl
  | k + 1, m, f => by
    rw [show k + 1 + m = (k + m) + 1 by omega, lsum_succ, lsum_succ]
    exact Finset.sum_congr rfl fun a _ => lsum_append M k m _

/-- `∑_{lists} ∏ g = (∑_M g)^n`. -/
theorem lsum_prod (M : Finset α) (g : α → ℝ) :
    ∀ n : ℕ, lsum M n (fun l => (l.map g).prod) = (∑ a ∈ M, g a) ^ n
  | 0 => by simp [lsum_zero]
  | n + 1 => by
    rw [lsum_succ, pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [List.map_cons, List.prod_cons]
    rw [lsum_const_mul, lsum_prod M g n, mul_comm]

/-- Sums over `Fintype.piFinset` of the constant family `M` are sums over lists. -/
theorem lsum_eq_piFinset (M : Finset α) :
    ∀ (n : ℕ) (f : List α → ℝ),
      lsum M n f = ∑ x ∈ Fintype.piFinset (fun _ : Fin n => M), f (List.ofFn x)
  | 0, f => by
    rw [lsum_zero]
    simp
  | n + 1, f => by
    rw [lsum_succ]
    simp_rw [lsum_eq_piFinset M n]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun x => (x 0, Fin.tail x)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hp.1
      · simpa using hp.2 j
    · intro x hx
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hx ⊢
      exact ⟨hx 0, fun j => hx j.succ⟩
    · intro p _
      simp
    · intro x _
      simp
    · intro p _
      simp [List.ofFn_succ]

/-! ## The abstract context -/

/-- The data and the two analytic inputs of the counting argument in the proof of Lemma
`cllt:sparse`: a finite set `M` of modes with nonnegative weights `ω`, frequencies `lam` and
heights `hgt ≤ Hmax`, the parameter `D ≥ 2` with `2t ≤ D`, the tolerance `ε` with
`4 D² ε ≤ e^{-Hmax}`, and eq. `cllt:jointheight`: `D^{-2} e^{-H} ≤ |λ| ≤ D² e^{-H}`. -/
structure SparseCtx (α : Type*) where
  M : Finset α
  ω : α → ℝ
  lam : α → ℝ
  hgt : α → ℝ
  D : ℝ
  ε : ℝ
  t : ℕ
  Hmax : ℝ
  ω_nonneg : ∀ x, 0 ≤ ω x
  two_le_D : 2 ≤ D
  t_le_D : 2 * (t : ℝ) ≤ D
  ε_pos : 0 < ε
  ε_le : 4 * D ^ 2 * ε ≤ Real.exp (-Hmax)
  hgt_le : ∀ x ∈ M, hgt x ≤ Hmax
  lam_le : ∀ x ∈ M, |lam x| ≤ D ^ 2 * Real.exp (-hgt x)
  lam_ge : ∀ x ∈ M, Real.exp (-hgt x) ≤ D ^ 2 * |lam x|

namespace SparseCtx

variable (c : SparseCtx α)

/-- The sum `S` of the frequencies of a list. -/
def fsum (l : List α) : ℝ := (l.map c.lam).sum

/-- The weight of a list: the product of the individual weights. -/
def wprod (l : List α) : ℝ := (l.map c.ω).prod

/-- A list sorted by nondecreasing heights. -/
def Sorted (l : List α) : Prop := l.Pairwise (fun a b => c.hgt a ≤ c.hgt b)

/-- The weight of the modes with height in `[x, x + Δ]`. -/
def win (x Δ : ℝ) : ℝ := ∑ ν ∈ c.M, if x ≤ c.hgt ν ∧ c.hgt ν ≤ x + Δ then c.ω ν else 0

/-- The total weight of the sorted lists of length `a` with `|R + S| ≤ ε`
(the quantity bounded in eq. `cllt:jointcount`). -/
def G (a : ℕ) (R : ℝ) : ℝ :=
  lsum c.M a (fun l => if c.Sorted l ∧ |R + c.fsum l| ≤ c.ε then c.wprod l else 0)

@[simp] theorem fsum_nil : c.fsum [] = 0 := rfl

@[simp] theorem fsum_cons (a : α) (l : List α) : c.fsum (a :: l) = c.lam a + c.fsum l := by
  simp [fsum]

theorem fsum_append (l₁ l₂ : List α) : c.fsum (l₁ ++ l₂) = c.fsum l₁ + c.fsum l₂ := by
  simp [fsum]

@[simp] theorem wprod_nil : c.wprod [] = 1 := rfl

@[simp] theorem wprod_cons (a : α) (l : List α) : c.wprod (a :: l) = c.ω a * c.wprod l := by
  simp [wprod]

theorem wprod_append (l₁ l₂ : List α) : c.wprod (l₁ ++ l₂) = c.wprod l₁ * c.wprod l₂ := by
  simp [wprod]

theorem wprod_nonneg (l : List α) : 0 ≤ c.wprod l := by
  unfold wprod
  apply List.prod_nonneg
  intro a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact c.ω_nonneg x

theorem sorted_cons (a : α) (l : List α) :
    c.Sorted (a :: l) ↔ (∀ b ∈ l, c.hgt a ≤ c.hgt b) ∧ c.Sorted l :=
  List.pairwise_cons

theorem D_pos : 0 < c.D := by linarith [c.two_le_D]

theorem win_nonneg (x Δ : ℝ) : 0 ≤ c.win x Δ :=
  Finset.sum_nonneg fun ν _ => by split_ifs <;> simp [c.ω_nonneg ν]

/-- The tail bound: by eq. `cllt:jointheight`, a list of modes of height at least `H` has
`|S| ≤ (length) D² e^{-H}`. -/
theorem abs_fsum_le (H : ℝ) :
    ∀ l : List α, (∀ x ∈ l, x ∈ c.M) → (∀ x ∈ l, H ≤ c.hgt x) →
      |c.fsum l| ≤ l.length * (c.D ^ 2 * Real.exp (-H))
  | [], _, _ => by simp
  | x :: l, hM, hH => by
    have ih := abs_fsum_le H l (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      (fun y hy => hH y (List.mem_cons_of_mem _ hy))
    have hx := c.lam_le x (hM x List.mem_cons_self)
    have hE : Real.exp (-c.hgt x) ≤ Real.exp (-H) :=
      Real.exp_le_exp.2 (by linarith [hH x List.mem_cons_self])
    have hD2 : 0 ≤ c.D ^ 2 := sq_nonneg _
    rw [fsum_cons, List.length_cons]
    calc |c.lam x + c.fsum l| ≤ |c.lam x| + |c.fsum l| := abs_add_le _ _
      _ ≤ c.D ^ 2 * Real.exp (-H) + l.length * (c.D ^ 2 * Real.exp (-H)) := by
          gcongr
          exact hx.trans (mul_le_mul_of_nonneg_left hE hD2)
      _ = ((l.length + 1 : ℕ) : ℝ) * (c.D ^ 2 * Real.exp (-H)) := by push_cast; ring

/-- In a sorted list every entry has height at least that of the head. -/
theorem sorted_head_le {a : α} {l : List α} (h : c.Sorted (a :: l)) :
    ∀ x ∈ a :: l, c.hgt a ≤ c.hgt x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact le_rfl
  · exact ((c.sorted_cons a l).1 h).1 x hx

theorem eps_le_exp {x : α} (hx : x ∈ c.M) : 4 * c.D ^ 2 * c.ε ≤ Real.exp (-c.hgt x) :=
  c.ε_le.trans (Real.exp_le_exp.2 (by linarith [c.hgt_le x hx]))

/-! ## Eq. `cllt:jointcount`: the three cases of the recursion -/

/-- The term of the first mode `μ` in the recursion for `G (a + 1) R`. -/
def term (a : ℕ) (R : ℝ) (μ : α) : ℝ :=
  lsum c.M a (fun l => if c.Sorted (μ :: l) ∧ |R + c.fsum (μ :: l)| ≤ c.ε
    then c.wprod (μ :: l) else 0)

theorem G_succ (a : ℕ) (R : ℝ) : c.G (a + 1) R = ∑ μ ∈ c.M, c.term a R μ := rfl

theorem G_zero_le (R : ℝ) : c.G 0 R ≤ 1 := by
  unfold G
  rw [lsum_zero]
  split_ifs <;> simp

theorem G_nonneg (a : ℕ) (R : ℝ) : 0 ≤ c.G a R :=
  lsum_nonneg _ _ _ fun l _ _ => by split_ifs <;> simp [c.wprod_nonneg l]

/-- Case A (and in general): dropping the first mode. -/
theorem term_le (a : ℕ) (R : ℝ) (μ : α) : c.term a R μ ≤ c.ω μ * c.G a (R + c.lam μ) := by
  unfold term G
  rw [← lsum_const_mul]
  refine lsum_le_lsum _ _ _ _ fun l _ _ => ?_
  by_cases h : c.Sorted (μ :: l) ∧ |R + c.fsum (μ :: l)| ≤ c.ε
  · rw [ite_eq_left h, ite_eq_left ⟨((c.sorted_cons μ l).1 h.1).2, by simpa [add_assoc] using h.2⟩,
      wprod_cons]
  · rw [ite_eq_right h]
    exact mul_nonneg (c.ω_nonneg μ) (by split_ifs <;> simp [c.wprod_nonneg l])

/-- Case B: `|R| > D³ e^{-H}` admits no completion. -/
theorem term_caseB (a : ℕ) (ha : a + 1 ≤ c.t) (R : ℝ) {μ : α} (hμ : μ ∈ c.M)
    (hR : c.D ^ 3 * Real.exp (-c.hgt μ) < |R|) : c.term a R μ ≤ 0 := by
  unfold term
  refine (lsum_le_lsum _ _ _ (fun _ => 0) fun l hl hlM => ?_).trans (lsum_zero_fun c.M a).le
  rw [ite_eq_right]
  rintro ⟨hs, hR'⟩
  have hM' : ∀ x ∈ μ :: l, x ∈ c.M := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hμ
    · exact hlM x hx
  have hT := c.abs_fsum_le (c.hgt μ) (μ :: l) hM' (c.sorted_head_le hs)
  rw [List.length_cons, hl] at hT
  have hE := c.eps_le_exp hμ
  have hD := c.two_le_D
  have htD := c.t_le_D
  set E := Real.exp (-c.hgt μ)
  have hEpos : 0 < E := Real.exp_pos _
  have hta : ((a + 1 : ℕ) : ℝ) ≤ c.t := by exact_mod_cast ha
  have h1 : ((a + 1 : ℕ) : ℝ) * (c.D ^ 2 * E) ≤ c.D ^ 3 * E / 2 := by
    have : ((a + 1 : ℕ) : ℝ) * c.D ^ 2 ≤ c.D ^ 3 / 2 := by
      have h2 : ((a + 1 : ℕ) : ℝ) ≤ c.D / 2 := by linarith
      calc ((a + 1 : ℕ) : ℝ) * c.D ^ 2 ≤ c.D / 2 * c.D ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = c.D ^ 3 / 2 := by ring
    nlinarith
  have h2 : c.ε ≤ c.D ^ 3 * E / 2 := by
    have hD5 : (1 : ℝ) ≤ 2 * c.D ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num) hD 5]
    have hε := c.ε_pos
    have hD3 : 0 ≤ c.D ^ 3 := by positivity
    calc c.ε = 1 * c.ε := (one_mul _).symm
      _ ≤ 2 * c.D ^ 5 * c.ε := mul_le_mul_of_nonneg_right hD5 hε.le
      _ = c.D ^ 3 * (4 * c.D ^ 2 * c.ε) / 2 := by ring
      _ ≤ c.D ^ 3 * E / 2 := by gcongr
  have : |R| ≤ |R + c.fsum (μ :: l)| + |c.fsum (μ :: l)| := by
    have := abs_sub_le R (R + c.fsum (μ :: l)) 0
    simp only [sub_zero] at this
    calc |R| ≤ |R - (R + c.fsum (μ :: l))| + |R + c.fsum (μ :: l)| := this
      _ = |R + c.fsum (μ :: l)| + |c.fsum (μ :: l)| := by
          rw [show R - (R + c.fsum (μ :: l)) = -c.fsum (μ :: l) by ring, abs_neg, add_comm]
  linarith

/-- In case C the first mode leaves a residual of modulus at least `D^{-2} e^{-H}/2`. -/
theorem caseC_lower {R : ℝ} {μ : α} (hμ : μ ∈ c.M) (hR : c.D ^ 3 * |R| < Real.exp (-c.hgt μ)) :
    Real.exp (-c.hgt μ) ≤ 2 * c.D ^ 2 * |R + c.lam μ| := by
  have hl := c.lam_ge μ hμ
  have hD := c.two_le_D
  have h1 : 2 * (c.D ^ 2 * |R|) ≤ c.D ^ 3 * |R| := by
    have : 2 * c.D ^ 2 ≤ c.D ^ 3 := by nlinarith [sq_nonneg c.D]
    nlinarith [abs_nonneg R]
  have h2 : |c.lam μ| ≤ |R + c.lam μ| + |R| := by
    calc |c.lam μ| = |(R + c.lam μ) - R| := by ring_nf
      _ ≤ |R + c.lam μ| + |R| := abs_sub _ _
  have hD2 : 0 ≤ c.D ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 hD2]

/-- Case C with no further term: impossible. -/
theorem term_caseC_zero (R : ℝ) {μ : α} (hμ : μ ∈ c.M)
    (hR : c.D ^ 3 * |R| < Real.exp (-c.hgt μ)) : c.term 0 R μ ≤ 0 := by
  unfold term
  rw [lsum_zero, ite_eq_right]
  rintro ⟨-, h⟩
  have h1 := c.caseC_lower hμ hR
  have h2 := c.eps_le_exp hμ
  simp only [fsum_cons, fsum_nil, add_zero] at h
  have hD2 : 0 < c.D ^ 2 := pow_pos c.D_pos 2
  have hε := c.ε_pos
  nlinarith [mul_le_mul_of_nonneg_left h hD2.le]

theorem exp_six_log : Real.exp (6 * Real.log c.D) = c.D ^ 6 := by
  rw [show (6 : ℝ) * Real.log c.D = Real.log (c.D ^ 6) by
    rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos c.D_pos 6)]

/-- The arithmetic of case C: a mandatory successor of height above `H + 6 log D` cannot
restore the residual. -/
theorem arith_caseC {D E E' ε x T n : ℝ} (hD : 2 ≤ D) (hn : 2 * n ≤ D)
    (hT : |T| ≤ n * (D ^ 2 * E')) (hE' : E' * D ^ 6 < E) (hx : E ≤ 2 * D ^ 2 * |x|)
    (hε : 4 * D ^ 2 * ε ≤ E) (hE'pos : 0 < E') : ε < |x + T| := by
  have hDpos : 0 < D := by linarith
  have h1 : |x| - |T| ≤ |x + T| := by
    have := abs_sub_abs_le_abs_sub x (-T)
    rwa [abs_neg, sub_neg_eq_add] at this
  have h2 : 4 * D ^ 2 * |T| ≤ 2 * D ^ 5 * E' := by
    have hD4 : 0 ≤ D ^ 4 := by positivity
    calc 4 * D ^ 2 * |T| ≤ 4 * D ^ 2 * (n * (D ^ 2 * E')) := by gcongr
      _ = 2 * n * (2 * D ^ 4 * E') := by ring
      _ ≤ D * (2 * D ^ 4 * E') := by gcongr
      _ = 2 * D ^ 5 * E' := by ring
  have h3 : 2 * D ^ 5 * E' < E := by
    have : D * (2 * D ^ 5 * E') < D * E := by
      calc D * (2 * D ^ 5 * E') = 2 * (E' * D ^ 6) := by ring
        _ < 2 * E := by linarith
        _ ≤ D * E := by
          have hE0 : 0 ≤ E := by
            have : 0 < E' * D ^ 6 := by positivity
            linarith
          nlinarith [mul_le_mul_of_nonneg_right hD hE0]
    exact lt_of_mul_lt_mul_left this hDpos.le
  have hD2 : 0 < 4 * D ^ 2 := by positivity
  have h4 : 4 * D ^ 2 * ε < 4 * D ^ 2 * (|x| - |T|) := by nlinarith
  have h5 : ε < |x| - |T| := lt_of_mul_lt_mul_left h4 hD2.le
  linarith

/-- Case C with a mandatory successor: the successor has height in `[H, H + 6 log D]`. -/
theorem term_caseC_succ (a : ℕ) (ha : a + 2 ≤ c.t) (R : ℝ) {μ : α} (hμ : μ ∈ c.M)
    (hR : c.D ^ 3 * |R| < Real.exp (-c.hgt μ)) :
    c.term (a + 1) R μ ≤ ∑ ν ∈ c.M,
      if c.hgt μ ≤ c.hgt ν ∧ c.hgt ν ≤ c.hgt μ + 6 * Real.log c.D then
        c.ω μ * c.ω ν * c.G a (R + c.lam μ + c.lam ν) else 0 := by
  unfold term
  rw [lsum_succ]
  refine Finset.sum_le_sum fun ν hν => ?_
  by_cases hw : c.hgt μ ≤ c.hgt ν ∧ c.hgt ν ≤ c.hgt μ + 6 * Real.log c.D
  · rw [ite_eq_left hw]
    unfold G
    rw [← lsum_const_mul]
    refine lsum_le_lsum _ _ _ _ fun l _ _ => ?_
    by_cases h : c.Sorted (μ :: ν :: l) ∧ |R + c.fsum (μ :: ν :: l)| ≤ c.ε
    · have hs : c.Sorted l := ((c.sorted_cons ν l).1 ((c.sorted_cons μ _).1 h.1).2).2
      rw [ite_eq_left h, ite_eq_left ⟨hs, by simpa [add_assoc] using h.2⟩, wprod_cons,
        wprod_cons, mul_assoc]
    · rw [ite_eq_right h]
      exact mul_nonneg (mul_nonneg (c.ω_nonneg μ) (c.ω_nonneg ν))
        (by split_ifs <;> simp [c.wprod_nonneg l])
  · rw [ite_eq_right hw]
    refine (lsum_le_lsum _ _ _ (fun _ => 0) fun l hl hlM => ?_).trans (lsum_zero_fun c.M a).le
    rw [ite_eq_right]
    rintro ⟨hs, hR'⟩
    have hs1 := (c.sorted_cons μ _).1 hs
    have hμν : c.hgt μ ≤ c.hgt ν := hs1.1 ν List.mem_cons_self
    have hbig : c.hgt μ + 6 * Real.log c.D < c.hgt ν := by
      by_contra hcon
      exact hw ⟨hμν, not_lt.1 hcon⟩
    have hM' : ∀ x ∈ ν :: l, x ∈ c.M := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hν
      · exact hlM x hx
    have hT := c.abs_fsum_le (c.hgt ν) (ν :: l) hM' (c.sorted_head_le hs1.2)
    rw [List.length_cons, hl] at hT
    have hE' : Real.exp (-c.hgt ν) * c.D ^ 6 < Real.exp (-c.hgt μ) := by
      rw [← c.exp_six_log, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by linarith)
    have hn : 2 * ((a + 1 : ℕ) : ℝ) ≤ c.D := by
      have : ((a + 1 : ℕ) : ℝ) ≤ c.t := by exact_mod_cast (by omega : a + 1 ≤ c.t)
      linarith [c.t_le_D]
    have key := arith_caseC c.two_le_D hn hT hE' (c.caseC_lower hμ hR)
      (c.eps_le_exp hμ) (Real.exp_pos _)
    rw [fsum_cons, ← add_assoc] at hR'
    linarith

/-- The weight of the first modes of case A lies in one window of width `6 log D`. -/
theorem sum_caseA_le (R : ℝ) :
    ∑ μ ∈ c.M, (if Real.exp (-c.hgt μ) ≤ c.D ^ 3 * |R| ∧
      |R| ≤ c.D ^ 3 * Real.exp (-c.hgt μ) then c.ω μ else 0) ≤
      c.win (-Real.log |R| - 3 * Real.log c.D) (6 * Real.log c.D) := by
  refine Finset.sum_le_sum fun μ _ => ?_
  by_cases h : Real.exp (-c.hgt μ) ≤ c.D ^ 3 * |R| ∧ |R| ≤ c.D ^ 3 * Real.exp (-c.hgt μ)
  · rw [ite_eq_left h]
    have hRpos : 0 < |R| := by
      have := Real.exp_pos (-c.hgt μ)
      by_contra hR0
      have : |R| = 0 := le_antisymm (not_lt.1 hR0) (abs_nonneg R)
      nlinarith [h.1]
    have hD3 : 0 < c.D ^ 3 := pow_pos c.D_pos 3
    have hlD : Real.log (c.D ^ 3) = 3 * Real.log c.D := by rw [Real.log_pow]; norm_num
    have h1 := Real.log_le_log (Real.exp_pos _) h.1
    have h2 := Real.log_le_log hRpos h.2
    rw [Real.log_exp, Real.log_mul hD3.ne' hRpos.ne', hlD] at h1
    rw [Real.log_mul hD3.ne' (Real.exp_pos _).ne', hlD, Real.log_exp] at h2
    rw [ite_eq_left ⟨by linarith, by linarith⟩]
  · rw [ite_eq_right h]
    split_ifs <;> simp [c.ω_nonneg μ]

/-- The pointwise bound for the term of one first mode, by cases A, B, C. -/
theorem term_le_split (a : ℕ) (ha : a + 1 ≤ c.t) (R Q : ℝ) (hQ0 : 0 ≤ Q)
    (hIH : ∀ R', c.G a R' ≤ Q ^ a) (Cb : α → ℝ) (hCb0 : ∀ μ, 0 ≤ Cb μ)
    (hC : ∀ μ ∈ c.M, c.D ^ 3 * |R| < Real.exp (-c.hgt μ) → c.term a R μ ≤ Cb μ) :
    ∀ μ ∈ c.M, c.term a R μ ≤
      (if Real.exp (-c.hgt μ) ≤ c.D ^ 3 * |R| ∧ |R| ≤ c.D ^ 3 * Real.exp (-c.hgt μ)
        then c.ω μ else 0) * Q ^ a +
      (if c.D ^ 3 * |R| < Real.exp (-c.hgt μ) then Cb μ else 0) := by
  intro μ hμ
  have hrhs0 : 0 ≤ (if c.D ^ 3 * |R| < Real.exp (-c.hgt μ) then Cb μ else 0) := by
    split_ifs
    · exact hCb0 μ
    · exact le_rfl
  have hlhs0 : 0 ≤ (if Real.exp (-c.hgt μ) ≤ c.D ^ 3 * |R| ∧
      |R| ≤ c.D ^ 3 * Real.exp (-c.hgt μ) then c.ω μ else 0) * Q ^ a := by
    refine mul_nonneg ?_ (pow_nonneg hQ0 _)
    split_ifs <;> simp [c.ω_nonneg μ]
  by_cases hB : c.D ^ 3 * Real.exp (-c.hgt μ) < |R|
  · exact (c.term_caseB a ha R hμ hB).trans (add_nonneg hlhs0 hrhs0)
  by_cases hAc : Real.exp (-c.hgt μ) ≤ c.D ^ 3 * |R|
  · rw [ite_eq_left ⟨hAc, not_lt.1 hB⟩]
    refine le_trans ?_ (le_add_of_nonneg_right hrhs0)
    exact (c.term_le a R μ).trans (mul_le_mul_of_nonneg_left (hIH _) (c.ω_nonneg μ))
  · have hCc : c.D ^ 3 * |R| < Real.exp (-c.hgt μ) := lt_of_not_ge hAc
    rw [ite_eq_left hCc]
    exact le_trans (hC μ hμ hCc) (le_add_of_nonneg_left hlhs0)

/-- Eq. `cllt:jointcount`: the total weight of the sorted lists of length `a ≤ t` whose final
residual (from any initial real residual `R`) has modulus at most `ε` is at most `Q^a`, where
`Q ≥ 2A`, `Q² ≥ 2 A₂ A`, `A` bounds the weight of every height window of width `6 log D` and
`A₂` the total weight. -/
theorem G_le (A A₂ Q : ℝ) (hA : ∀ x, c.win x (6 * Real.log c.D) ≤ A)
    (hA₂ : ∑ ν ∈ c.M, c.ω ν ≤ A₂) (hQ1 : 2 * A ≤ Q) (hQ2 : 2 * (A₂ * A) ≤ Q ^ 2) :
    ∀ a, a ≤ c.t → ∀ R, c.G a R ≤ Q ^ a := by
  have hA0 : 0 ≤ A := (c.win_nonneg 0 _).trans (hA 0)
  have hQ0 : 0 ≤ Q := by linarith
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ha R
  rcases a with _ | a
  · simpa using c.G_zero_le R
  have hAwin := (c.sum_caseA_le R).trans (hA _)
  have hfirst := mul_le_mul_of_nonneg_right hAwin (pow_nonneg hQ0 a)
  rw [G_succ]
  rcases a with _ | a'
  · have hpt := c.term_le_split 0 ha R Q hQ0 (ih 0 (by omega) (by omega)) (fun _ => 0)
      (fun _ => le_rfl) (fun μ hμ hC => c.term_caseC_zero R hμ hC)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [ite_self, Finset.sum_const_zero, add_zero, pow_zero, mul_one, zero_add,
      pow_one] at hfirst ⊢
    linarith
  · have hCb : ∀ μ ∈ c.M, c.D ^ 3 * |R| < Real.exp (-c.hgt μ) →
        c.term (a' + 1) R μ ≤ c.ω μ * A * Q ^ a' := by
      intro μ hμ hC
      refine (c.term_caseC_succ a' ha R hμ hC).trans ?_
      have hG : ∀ ν ∈ c.M, (if c.hgt μ ≤ c.hgt ν ∧ c.hgt ν ≤ c.hgt μ + 6 * Real.log c.D then
          c.ω μ * c.ω ν * c.G a' (R + c.lam μ + c.lam ν) else 0) ≤
          c.ω μ * Q ^ a' * (if c.hgt μ ≤ c.hgt ν ∧ c.hgt ν ≤ c.hgt μ + 6 * Real.log c.D then
            c.ω ν else 0) := by
        intro ν _
        split_ifs
        · have := ih a' (by omega) (by omega) (R + c.lam μ + c.lam ν)
          have h0 := mul_nonneg (c.ω_nonneg μ) (c.ω_nonneg ν)
          calc c.ω μ * c.ω ν * c.G a' (R + c.lam μ + c.lam ν) ≤ c.ω μ * c.ω ν * Q ^ a' :=
                mul_le_mul_of_nonneg_left this h0
            _ = c.ω μ * Q ^ a' * c.ω ν := by ring
        · simp
      refine (Finset.sum_le_sum hG).trans ?_
      rw [← Finset.mul_sum]
      show c.ω μ * Q ^ a' * c.win (c.hgt μ) (6 * Real.log c.D) ≤ c.ω μ * A * Q ^ a'
      have := mul_le_mul_of_nonneg_left (hA (c.hgt μ))
        (mul_nonneg (c.ω_nonneg μ) (pow_nonneg hQ0 a'))
      linarith
    have hpt := c.term_le_split (a' + 1) ha R Q hQ0 (ih (a' + 1) (by omega) (by omega))
      (fun μ => c.ω μ * A * Q ^ a')
      (fun μ => mul_nonneg (mul_nonneg (c.ω_nonneg μ) hA0) (pow_nonneg hQ0 _)) hCb
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsecond : ∑ μ ∈ c.M, (if c.D ^ 3 * |R| < Real.exp (-c.hgt μ) then
        c.ω μ * A * Q ^ a' else 0) ≤ A₂ * A * Q ^ a' := by
      calc ∑ μ ∈ c.M, (if c.D ^ 3 * |R| < Real.exp (-c.hgt μ) then
            c.ω μ * A * Q ^ a' else 0) ≤ ∑ μ ∈ c.M, c.ω μ * (A * Q ^ a') := by
            refine Finset.sum_le_sum fun μ _ => ?_
            split_ifs
            · rw [mul_assoc]
            · exact mul_nonneg (c.ω_nonneg μ) (mul_nonneg hA0 (pow_nonneg hQ0 _))
        _ = (∑ μ ∈ c.M, c.ω μ) * (A * Q ^ a') := by rw [Finset.sum_mul]
        _ ≤ A₂ * (A * Q ^ a') :=
            mul_le_mul_of_nonneg_right hA₂ (mul_nonneg hA0 (pow_nonneg hQ0 _))
        _ = A₂ * A * Q ^ a' := by ring
    have h1 : A * Q ^ (a' + 1) ≤ Q ^ (a' + 1 + 1) / 2 := by
      have := mul_le_mul_of_nonneg_right hQ1 (pow_nonneg hQ0 (a' + 1))
      rw [pow_succ Q (a' + 1)]
      linarith
    have h2 : A₂ * A * Q ^ a' ≤ Q ^ (a' + 1 + 1) / 2 := by
      have := mul_le_mul_of_nonneg_right hQ2 (pow_nonneg hQ0 a')
      rw [show a' + 1 + 1 = a' + 2 from rfl, pow_add]
      nlinarith
    linarith

/-! ## The compulsory cluster -/

/-- The cluster window: all entries after the first have height in `[H, H + Δ]`, `H` the height
of the first entry. -/
def ClusterWin (Δ : ℝ) : List α → Prop
  | [] => True
  | y :: p => ∀ x ∈ p, c.hgt y ≤ c.hgt x ∧ c.hgt x ≤ c.hgt y + Δ

/-- The abstract form of eq. `cllt:jointbaker`, with `K = C (log L)^κ`: a nonzero sum of at most
`t` modes of `M` with heights in `[H_lo, H_hi]` has modulus at least
`e^{-H_lo} exp(−K ((H_hi − H_lo) + log D))`. -/
def BakerBound (K : ℝ) : Prop :=
  ∀ v : List α, v ≠ [] → v.length ≤ c.t → (∀ x ∈ v, x ∈ c.M) →
    ∀ Hlo Hhi : ℝ, (∀ x ∈ v, Hlo ≤ c.hgt x ∧ c.hgt x ≤ Hhi) → c.fsum v ≠ 0 →
      Real.exp (-Hlo) * Real.exp (-(K * ((Hhi - Hlo) + Real.log c.D))) ≤ |c.fsum v|

theorem exp_three_log : Real.exp (3 * Real.log c.D) = c.D ^ 3 := by
  rw [show (3 : ℝ) * Real.log c.D = Real.log (c.D ^ 3) by
    rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos c.D_pos 3)]

theorem log_D_nonneg : 0 ≤ Real.log c.D := Real.log_nonneg (by linarith [c.two_le_D])

/-- One step of the cluster recursion (paper: `B_{n+1} + log D ≤ C' (log L) (B_n + log D)`,
here with `ρ = 4 + K`). -/
theorem cluster_step (K : ℝ) (hK : 0 ≤ K) (hBk : c.BakerBound K) (t₀ : ℕ)
    (hclu : 2 * c.ε ≤ Real.exp (-c.Hmax) * Real.exp (-(K * ((4 + K) ^ t₀ * Real.log c.D))))
    (s : List α) (hs : c.Sorted s) (hsM : ∀ x ∈ s, x ∈ c.M) (hlen : s.length ≤ c.t)
    (hpre : ∀ p r, s = p ++ r → p ≠ [] → c.fsum p ≠ 0) (hS : |c.fsum s| ≤ c.ε)
    (H₀ : ℝ) (hH₀ : ∀ x ∈ s, H₀ ≤ c.hgt x) (hH₀M : H₀ ≤ c.Hmax)
    (m : ℕ) (hm : m + 1 ≤ t₀) (p r : List α) (hpr : s = p ++ r) (hp : p.length = m + 1)
    (hpH : ∀ x ∈ p, c.hgt x ≤ H₀ + ((4 + K) ^ m - 1) * Real.log c.D) :
    ∃ z r', r = z :: r' ∧ c.hgt z ≤ H₀ + ((4 + K) ^ (m + 1) - 1) * Real.log c.D := by
  set ρ := 4 + K with hρ
  have hρ1 : 1 ≤ ρ := by linarith
  have hlogD := c.log_D_nonneg
  have hpne : p ≠ [] := by
    intro h
    rw [h] at hp
    simp at hp
  have hV0 := hpre p r hpr hpne
  have hpM : ∀ x ∈ p, x ∈ c.M := fun x hx => hsM x (by rw [hpr]; exact List.mem_append_left _ hx)
  have hplen : p.length ≤ c.t := by
    have : s.length = p.length + r.length := by rw [hpr, List.length_append]
    omega
  have hV := hBk p hpne hplen hpM H₀ (H₀ + (ρ ^ m - 1) * Real.log c.D)
    (fun x hx => ⟨hH₀ x (by rw [hpr]; exact List.mem_append_left _ hx), hpH x hx⟩) hV0
  rw [show H₀ + (ρ ^ m - 1) * Real.log c.D - H₀ + Real.log c.D = ρ ^ m * Real.log c.D by ring]
    at hV
  set X := Real.exp (-H₀) * Real.exp (-(K * (ρ ^ m * Real.log c.D))) with hX
  have hXpos : 0 < X := by positivity
  -- `|V| ≥ 2ε`
  have h2ε : 2 * c.ε ≤ X := by
    refine hclu.trans ?_
    have hm' : ρ ^ m ≤ ρ ^ t₀ := pow_le_pow_right₀ hρ1 (by omega)
    rw [hX]
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 ?_) (by positivity)
      (by positivity)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hlogD) hK
    linarith
  have hεpos := c.ε_pos
  -- there is a next term
  have hsum : c.fsum s = c.fsum p + c.fsum r := by rw [hpr, fsum_append]
  rcases r with _ | ⟨z, r'⟩
  · exfalso
    rw [hsum, fsum_nil, add_zero] at hS
    linarith
  refine ⟨z, r', rfl, ?_⟩
  have hzs : c.Sorted (z :: r') := by
    have := hs
    rw [hpr] at this
    exact (List.pairwise_append.1 this).2.1
  have hzM : ∀ x ∈ z :: r', x ∈ c.M := fun x hx => hsM x (by rw [hpr]; exact List.mem_append_right _ hx)
  have hT := c.abs_fsum_le (c.hgt z) (z :: r') hzM (c.sorted_head_le hzs)
  have hzlen : ((z :: r').length : ℝ) ≤ c.t := by
    have : s.length = p.length + (z :: r').length := by rw [hpr, List.length_append]
    exact_mod_cast (by omega : (z :: r').length ≤ c.t)
  have htpos : (0 : ℝ) < c.t := by
    have : 1 ≤ s.length := by rw [hpr, List.length_append, hp]; omega
    exact_mod_cast (by omega : 0 < c.t)
  have hD := c.two_le_D
  have hDpos := c.D_pos
  set Ez := Real.exp (-c.hgt z)
  have hEz : 0 < Ez := Real.exp_pos _
  have hT' : |c.fsum (z :: r')| ≤ c.t * (c.D ^ 2 * Ez) :=
    hT.trans (mul_le_mul_of_nonneg_right hzlen (by positivity))
  -- `|V| / 2 ≤ |tail|`
  have hhalf : X ≤ 2 * (c.t * (c.D ^ 2 * Ez)) := by
    have h1 : |c.fsum p| ≤ |c.fsum s| + |c.fsum (z :: r')| := by
      rw [hsum]
      calc |c.fsum p| = |(c.fsum p + c.fsum (z :: r')) - c.fsum (z :: r')| := by ring_nf
        _ ≤ |c.fsum p + c.fsum (z :: r')| + |c.fsum (z :: r')| := abs_sub _ _
    linarith
  by_contra hcon'
  have hcon := lt_of_not_ge hcon'
  -- then `Ez D³ < X`
  have hlt : Ez * c.D ^ 3 < X := by
    rw [← c.exp_three_log, ← Real.exp_add, hX, ← Real.exp_add]
    refine Real.exp_lt_exp.2 ?_
    have : ((4 + K) ^ (m + 1) - 1) * Real.log c.D ≥ 3 * Real.log c.D +
        K * (ρ ^ m * Real.log c.D) := by
      have hρm : 1 ≤ ρ ^ m := one_le_pow₀ hρ1
      rw [pow_succ]
      nlinarith
    linarith
  have h3 : X * c.D ≤ 2 * c.t * (c.D ^ 3 * Ez) := by nlinarith
  have h4 : 2 * c.t * (c.D ^ 3 * Ez) < 2 * c.t * X := by
    have := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * c.t)
    linarith
  have h5 : 2 * c.t * X ≤ c.D * X := mul_le_mul_of_nonneg_right c.t_le_D hXpos.le
  linarith

/-- The compulsory cluster: a sorted list of modes whose nonempty prefixes have nonzero
sums and whose total sum has modulus at most `ε` starts with at least `t₀` terms whose
heights lie in `[H, H + ρ^{t₀} log D]`, `H` the first height. -/
theorem cluster (K : ℝ) (hK : 0 ≤ K) (hBk : c.BakerBound K) (t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    (hclu : 2 * c.ε ≤ Real.exp (-c.Hmax) * Real.exp (-(K * ((4 + K) ^ t₀ * Real.log c.D))))
    (s : List α) (hs : c.Sorted s) (hsM : ∀ x ∈ s, x ∈ c.M) (hlen : s.length ≤ c.t)
    (hne : s ≠ []) (hpre : ∀ p r, s = p ++ r → p ≠ [] → c.fsum p ≠ 0) (hS : |c.fsum s| ≤ c.ε) :
    ∃ p r, s = p ++ r ∧ p.length = t₀ ∧
      c.ClusterWin ((4 + K) ^ t₀ * Real.log c.D) p := by
  obtain ⟨y, s', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hH₀ := c.sorted_head_le hs
  have hyM := hsM y List.mem_cons_self
  have hlogD := c.log_D_nonneg
  have hρ1 : 1 ≤ 4 + K := by linarith
  -- the recursion, for `m + 1 ≤ t₀`
  have key : ∀ m, m + 1 ≤ t₀ → ∃ p r, y :: s' = p ++ r ∧ p.length = m + 1 ∧
      ∀ x ∈ p, c.hgt x ≤ c.hgt y + ((4 + K) ^ m - 1) * Real.log c.D := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[y], s', rfl, rfl, ?_⟩
      intro x hx
      rw [List.mem_singleton.1 hx]
      simp
    | succ m ih =>
      intro hm
      obtain ⟨p, r, hpr, hp, hpH⟩ := ih (by omega)
      obtain ⟨z, r', rfl, hz⟩ := c.cluster_step K hK hBk t₀ hclu (y :: s') hs hsM hlen hpre hS
        (c.hgt y) hH₀ (c.hgt_le y hyM) m (by omega) p r hpr hp hpH
      refine ⟨p ++ [z], r', by rw [hpr]; simp, by simp [hp], ?_⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · refine (hpH x hx).trans ?_
        have : (4 + K) ^ m ≤ (4 + K) ^ (m + 1) := pow_le_pow_right₀ hρ1 (by omega)
        nlinarith
      · rw [List.mem_singleton.1 hx]
        exact hz
  obtain ⟨p, r, hpr, hp, hpH⟩ := key (t₀ - 1) (by omega)
  refine ⟨p, r, hpr, by omega, ?_⟩
  rcases p with _ | ⟨y', p'⟩
  · simp at hp
  · have hy' : y' = y := (List.cons_eq_cons.1 (by simpa using hpr.symm)).1
    subst hy'
    intro x hx
    refine ⟨hH₀ x (by rw [hpr]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)), ?_⟩
    refine (hpH x (List.mem_cons_of_mem _ hx)).trans ?_
    have : (4 + K) ^ (t₀ - 1) ≤ (4 + K) ^ t₀ := pow_le_pow_right₀ hρ1 (by omega)
    nlinarith

/-! ## The final count -/

theorem prod_ite_pos (P : α → Prop) [DecidablePred P] :
    ∀ l : List α, (∀ x ∈ l, P x) → (l.map (fun x => if P x then c.ω x else 0)).prod = c.wprod l
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.prod_cons, prod_ite_pos P l (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      ite_eq_left (h x List.mem_cons_self), wprod_cons]

theorem prod_ite_neg (P : α → Prop) [DecidablePred P] (l : List α) (h : ¬ ∀ x ∈ l, P x) :
    (l.map (fun x => if P x then c.ω x else 0)).prod = 0 := by
  simp only [not_forall] at h
  obtain ⟨x, hx, hPx⟩ := h
  exact List.prod_eq_zero (List.mem_map.2 ⟨x, hx, ite_eq_right hPx⟩)

/-- The weight of the cluster positions (paper: "the total number of height choices is at most
`C^{t₀} L^{1+(δ₀/4)(t₀−1)}`. Each costs at most `(log L)^{10}` in modes"): the first mode is
free, the others lie in a window of width `Δ` above it. -/
theorem cluster_weight (Δ A₂ AΔ : ℝ) (hA₂ : ∑ ν ∈ c.M, c.ω ν ≤ A₂)
    (hAΔ : ∀ x, c.win x Δ ≤ AΔ) (n : ℕ) :
    lsum c.M (n + 1) (fun p => if c.ClusterWin Δ p then c.wprod p else 0) ≤ A₂ * AΔ ^ n := by
  have hAΔ0 : 0 ≤ AΔ := (c.win_nonneg 0 Δ).trans (hAΔ 0)
  rw [lsum_succ]
  have key : ∀ y ∈ c.M, lsum c.M n (fun l => if c.ClusterWin Δ (y :: l) then c.wprod (y :: l)
      else 0) = c.ω y * c.win (c.hgt y) Δ ^ n := by
    intro y _
    have h1 : (fun l => if c.ClusterWin Δ (y :: l) then c.wprod (y :: l) else 0) = fun l =>
        c.ω y * (l.map (fun x => if c.hgt y ≤ c.hgt x ∧ c.hgt x ≤ c.hgt y + Δ
          then c.ω x else 0)).prod := by
      funext l
      by_cases hw : c.ClusterWin Δ (y :: l)
      · rw [ite_eq_left hw, wprod_cons, c.prod_ite_pos _ l hw]
      · rw [ite_eq_right hw, c.prod_ite_neg _ l hw, mul_zero]
    rw [h1, lsum_const_mul, lsum_prod]
    rfl
  rw [Finset.sum_congr rfl key]
  calc ∑ y ∈ c.M, c.ω y * c.win (c.hgt y) Δ ^ n ≤ ∑ y ∈ c.M, c.ω y * AΔ ^ n :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (c.win_nonneg _ _) (hAΔ _) n) (c.ω_nonneg y)
    _ = (∑ y ∈ c.M, c.ω y) * AΔ ^ n := by rw [Finset.sum_mul]
    _ ≤ A₂ * AΔ ^ n := mul_le_mul_of_nonneg_right hA₂ (pow_nonneg hAΔ0 n)

/-- A list that starts with a cluster of `t₀` modes in a window of width `Δ`. -/
def ClOK (t₀ : ℕ) (Δ : ℝ) (s : List α) : Prop :=
  ∃ p r, s = p ++ r ∧ p.length = t₀ ∧ c.ClusterWin Δ p

/-- The weight of a suffix: sorted, starting with a cluster, final residual at most `ε`. -/
def Csf (t₀ : ℕ) (Δ : ℝ) (s : List α) : ℝ :=
  if c.Sorted s ∧ c.ClOK t₀ Δ s ∧ |c.fsum s| ≤ c.ε then c.wprod s else 0

/-- The weight of a prefix: sorted with sum zero. -/
def Zf (p : List α) : ℝ := if c.Sorted p ∧ c.fsum p = 0 then c.wprod p else 0

theorem Csf_nonneg (t₀ : ℕ) (Δ : ℝ) (s : List α) : 0 ≤ c.Csf t₀ Δ s := by
  unfold Csf; split_ifs <;> simp [c.wprod_nonneg s]

theorem Zf_nonneg (p : List α) : 0 ≤ c.Zf p := by
  unfold Zf; split_ifs <;> simp [c.wprod_nonneg p]

theorem Z_le (A A₂ Q : ℝ) (hA : ∀ x, c.win x (6 * Real.log c.D) ≤ A)
    (hA₂ : ∑ ν ∈ c.M, c.ω ν ≤ A₂) (hQ1 : 2 * A ≤ Q) (hQ2 : 2 * (A₂ * A) ≤ Q ^ 2)
    (k : ℕ) (hk : k ≤ c.t) : lsum c.M k c.Zf ≤ Q ^ k := by
  refine le_trans ?_ (c.G_le A A₂ Q hA hA₂ hQ1 hQ2 k hk 0)
  refine lsum_le_lsum _ _ _ _ fun p _ _ => ?_
  unfold Zf
  by_cases h : c.Sorted p ∧ c.fsum p = 0
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, by rw [h.2]; simp [c.ε_pos.le]⟩]
  · rw [ite_eq_right h]
    split_ifs <;> simp [c.wprod_nonneg p]

theorem Cs_short (t₀ : ℕ) (Δ : ℝ) (m : ℕ) (hm : m < t₀) : lsum c.M m (c.Csf t₀ Δ) ≤ 0 := by
  refine (lsum_le_lsum _ _ _ (fun _ => 0) fun s hs _ => ?_).trans (lsum_zero_fun c.M m).le
  unfold Csf
  rw [ite_eq_right]
  rintro ⟨-, ⟨p, r, hpr, hp, -⟩, -⟩
  have : s.length = p.length + r.length := by rw [hpr, List.length_append]
  omega

theorem Cs_le (A A₂ Q AΔ Δ : ℝ) (hA : ∀ x, c.win x (6 * Real.log c.D) ≤ A)
    (hA₂ : ∑ ν ∈ c.M, c.ω ν ≤ A₂) (hQ1 : 2 * A ≤ Q) (hQ2 : 2 * (A₂ * A) ≤ Q ^ 2)
    (hAΔ : ∀ x, c.win x Δ ≤ AΔ) (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (m : ℕ) (hm : t₀ + m ≤ c.t) :
    lsum c.M (t₀ + m) (c.Csf t₀ Δ) ≤ A₂ * AΔ ^ (t₀ - 1) * Q ^ m := by
  have hA0 : 0 ≤ A := (c.win_nonneg 0 _).trans (hA 0)
  have hQ0 : 0 ≤ Q := by linarith
  rw [lsum_append]
  calc lsum c.M t₀ (fun p => lsum c.M m (fun r => c.Csf t₀ Δ (p ++ r)))
      ≤ lsum c.M t₀ (fun p => (if c.ClusterWin Δ p then c.wprod p else 0) * Q ^ m) := by
        refine lsum_le_lsum _ _ _ _ fun p hp _ => ?_
        have hw0 : 0 ≤ (if c.ClusterWin Δ p then c.wprod p else 0) := by
          split_ifs <;> simp [c.wprod_nonneg p]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (c.G_le A A₂ Q hA hA₂ hQ1 hQ2 m (by omega) (c.fsum p)) hw0)
        unfold G
        rw [← lsum_const_mul]
        refine lsum_le_lsum _ _ _ _ fun r _ _ => ?_
        unfold Csf
        by_cases h : c.Sorted (p ++ r) ∧ c.ClOK t₀ Δ (p ++ r) ∧ |c.fsum (p ++ r)| ≤ c.ε
        · obtain ⟨p₁, r₁, h1, hl1, hw1⟩ := h.2.1
          have hpp : p = p₁ := (List.append_inj h1 (by rw [hp, hl1])).1
          subst hpp
          have hsr : c.Sorted r := (List.pairwise_append.1 h.1).2.1
          rw [ite_eq_left h, ite_eq_left hw1,
            ite_eq_left ⟨hsr, by rw [← fsum_append]; exact h.2.2⟩, wprod_append]
        · rw [ite_eq_right h]
          exact mul_nonneg hw0 (by split_ifs <;> simp [c.wprod_nonneg r])
    _ = lsum c.M t₀ (fun p => if c.ClusterWin Δ p then c.wprod p else 0) * Q ^ m :=
        lsum_mul_const _ _ _ _
    _ ≤ A₂ * AΔ ^ (t₀ - 1) * Q ^ m := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hQ0 m)
        obtain ⟨n, rfl⟩ : ∃ n, t₀ = n + 1 := ⟨t₀ - 1, by omega⟩
        simpa using c.cluster_weight Δ A₂ AΔ hA₂ hAΔ n

/-- The decomposition by the longest prefix of sum zero (paper: "take the longest prefix of
sum zero, possibly empty"), with the compulsory cluster at the start of the suffix. -/
theorem main_pt (K : ℝ) (hK : 0 ≤ K) (hBk : c.BakerBound K) (t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    (hclu : 2 * c.ε ≤ Real.exp (-c.Hmax) * Real.exp (-(K * ((4 + K) ^ t₀ * Real.log c.D))))
    (l : List α) (hl : l.length = c.t) (hlM : ∀ x ∈ l, x ∈ c.M) :
    (if c.Sorted l ∧ c.fsum l ≠ 0 ∧ |c.fsum l| ≤ c.ε then c.wprod l else 0) ≤
      ∑ k ∈ Finset.range (c.t + 1),
        c.Zf (l.take k) * c.Csf t₀ ((4 + K) ^ t₀ * Real.log c.D) (l.drop k) := by
  have hnn : ∀ k ∈ Finset.range (c.t + 1), 0 ≤
      c.Zf (l.take k) * c.Csf t₀ ((4 + K) ^ t₀ * Real.log c.D) (l.drop k) :=
    fun k _ => mul_nonneg (c.Zf_nonneg _) (c.Csf_nonneg _ _ _)
  by_cases h : c.Sorted l ∧ c.fsum l ≠ 0 ∧ |c.fsum l| ≤ c.ε
  swap
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg hnn
  rw [ite_eq_left h]
  set k := Nat.findGreatest (fun k => c.fsum (l.take k) = 0) c.t with hkdef
  have hkt : k ≤ c.t := Nat.findGreatest_le _
  have hk0 : c.fsum (l.take k) = 0 :=
    Nat.findGreatest_spec (P := fun k => c.fsum (l.take k) = 0) (m := 0) (Nat.zero_le _) (by simp)
  have hgreat : ∀ j, k < j → j ≤ c.t → c.fsum (l.take j) ≠ 0 :=
    fun j hj hjt => Nat.findGreatest_is_greatest hj hjt
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hsum : c.fsum l = c.fsum (l.take k) + c.fsum (l.drop k) := by
    rw [← fsum_append, List.take_append_drop]
  have hsS : c.Sorted (l.drop k) := List.Pairwise.sublist (List.drop_sublist k l) h.1
  have hpS : c.Sorted (l.take k) := List.Pairwise.sublist (List.take_sublist k l) h.1
  have hsM : ∀ x ∈ l.drop k, x ∈ c.M := fun x hx => hlM x (List.mem_of_mem_drop hx)
  have hslen : (l.drop k).length ≤ c.t := by rw [List.length_drop, hl]; omega
  have hfs : c.fsum (l.drop k) = c.fsum l := by rw [hsum, hk0, zero_add]
  have hne : l.drop k ≠ [] := by
    intro h0
    apply h.2.1
    rw [← hfs, h0, fsum_nil]
  have htk : (l.take k).length = k := by rw [List.length_take, hl]; omega
  have hpre : ∀ p r, l.drop k = p ++ r → p ≠ [] → c.fsum p ≠ 0 := by
    intro p r hpr hp h0
    have hl' : l = l.take k ++ (p ++ r) := by rw [← hpr]; exact hsplit
    have hlen : k + p.length ≤ c.t := by
      have : l.length = k + (p.length + r.length) := by
        rw [hl', List.length_append, htk, List.length_append]
      omega
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hp
    apply hgreat (k + p.length) (by omega) hlen
    have : (l.take k ++ (p ++ r)).take ((l.take k).length + p.length) = l.take k ++ p := by
      rw [List.take_length_add_append, List.take_left' rfl]
    rw [htk, ← hl'] at this
    rw [this, fsum_append, hk0, h0, add_zero]
  have hS : |c.fsum (l.drop k)| ≤ c.ε := by rw [hfs]; exact h.2.2
  obtain ⟨p, r, hpr, hp, hw⟩ :=
    c.cluster K hK hBk t₀ ht₀ hclu (l.drop k) hsS hsM hslen hne hpre hS
  have hterm : c.Zf (l.take k) * c.Csf t₀ ((4 + K) ^ t₀ * Real.log c.D) (l.drop k) =
      c.wprod l := by
    unfold Zf Csf
    rw [ite_eq_left ⟨hpS, hk0⟩, ite_eq_left ⟨hsS, ⟨p, r, hpr, hp, hw⟩, hS⟩, ← wprod_append,
      ← hsplit]
  rw [← hterm]
  exact Finset.single_le_sum (f := fun k =>
    c.Zf (l.take k) * c.Csf t₀ ((4 + K) ^ t₀ * Real.log c.D) (l.drop k)) hnn
    (Finset.mem_range.2 (by omega))

/-- The total weight of the sorted lists of length `t` with `0 < |S| ≤ ε`. -/
def Main : ℝ :=
  lsum c.M c.t (fun l => if c.Sorted l ∧ c.fsum l ≠ 0 ∧ |c.fsum l| ≤ c.ε then c.wprod l else 0)

/-- The final count of the proof of Lemma `cllt:sparse` for sorted lists (before the sorting
factor `t!`): `t + 1` choices of the zero prefix, `Q` per prefix or tail term
(eq. `cllt:jointcount`) and the cluster weight `A₂ AΔ^{t₀−1}`. -/
theorem main_le (K : ℝ) (hK : 0 ≤ K) (hBk : c.BakerBound K) (t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    (hclu : 2 * c.ε ≤ Real.exp (-c.Hmax) * Real.exp (-(K * ((4 + K) ^ t₀ * Real.log c.D))))
    (A A₂ Q AΔ : ℝ) (hA : ∀ x, c.win x (6 * Real.log c.D) ≤ A)
    (hA₂ : ∑ ν ∈ c.M, c.ω ν ≤ A₂) (hQ1 : 2 * A ≤ Q) (hQ2 : 2 * (A₂ * A) ≤ Q ^ 2)
    (hAΔ : ∀ x, c.win x ((4 + K) ^ t₀ * Real.log c.D) ≤ AΔ) :
    c.Main ≤ (c.t + 1 : ℝ) *
      (if t₀ ≤ c.t then Q ^ (c.t - t₀) * (A₂ * AΔ ^ (t₀ - 1)) else 0) := by
  set Δ := (4 + K) ^ t₀ * Real.log c.D with hΔ
  have hA0 : 0 ≤ A := (c.win_nonneg 0 _).trans (hA 0)
  have hQ0 : 0 ≤ Q := by linarith
  have hA₂0 : 0 ≤ A₂ := (Finset.sum_nonneg fun ν _ => c.ω_nonneg ν).trans hA₂
  have hAΔ0 : 0 ≤ AΔ := (c.win_nonneg 0 _).trans (hAΔ 0)
  unfold Main
  refine (lsum_le_lsum _ _ _ _ fun l hl hlM => c.main_pt K hK hBk t₀ ht₀ hclu l hl hlM).trans ?_
  rw [lsum_finset_sum]
  have hterm : ∀ k ∈ Finset.range (c.t + 1),
      lsum c.M c.t (fun l => c.Zf (l.take k) * c.Csf t₀ Δ (l.drop k)) ≤
        (if t₀ ≤ c.t then Q ^ (c.t - t₀) * (A₂ * AΔ ^ (t₀ - 1)) else 0) := by
    intro k hk
    have hk' : k ≤ c.t := by have := Finset.mem_range.1 hk; omega
    have e : lsum c.M c.t (fun l => c.Zf (l.take k) * c.Csf t₀ Δ (l.drop k)) =
        lsum c.M k c.Zf * lsum c.M (c.t - k) (c.Csf t₀ Δ) := by
      rw [show lsum c.M c.t (fun l => c.Zf (l.take k) * c.Csf t₀ Δ (l.drop k)) =
          lsum c.M (k + (c.t - k)) (fun l => c.Zf (l.take k) * c.Csf t₀ Δ (l.drop k)) by
            congr 1; omega, lsum_append, ← lsum_mul_const]
      refine lsum_congr _ _ _ _ fun p hp _ => ?_
      rw [← lsum_const_mul]
      refine lsum_congr _ _ _ _ fun s _ _ => ?_
      rw [List.take_left' hp, List.drop_left' hp]
    rw [e]
    have hZ := c.Z_le A A₂ Q hA hA₂ hQ1 hQ2 k hk'
    have hZ0 : 0 ≤ lsum c.M k c.Zf := lsum_nonneg _ _ _ fun p _ _ => c.Zf_nonneg p
    by_cases hshort : c.t - k < t₀
    · have := c.Cs_short t₀ Δ (c.t - k) hshort
      have h0 : lsum c.M k c.Zf * lsum c.M (c.t - k) (c.Csf t₀ Δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hZ0 this
      refine h0.trans ?_
      split_ifs
      · exact mul_nonneg (pow_nonneg hQ0 _) (mul_nonneg hA₂0 (pow_nonneg hAΔ0 _))
      · exact le_rfl
    · have ht₀t : t₀ ≤ c.t := by omega
      rw [ite_eq_left ht₀t]
      obtain ⟨m, hm⟩ : ∃ m, c.t - k = t₀ + m := ⟨c.t - k - t₀, by omega⟩
      rw [hm]
      have hCs := c.Cs_le A A₂ Q AΔ Δ hA hA₂ hQ1 hQ2 hAΔ t₀ ht₀ m (by omega)
      have hCs0 : 0 ≤ lsum c.M (t₀ + m) (c.Csf t₀ Δ) :=
        lsum_nonneg _ _ _ fun s _ _ => c.Csf_nonneg _ _ s
      calc lsum c.M k c.Zf * lsum c.M (t₀ + m) (c.Csf t₀ Δ)
          ≤ Q ^ k * (A₂ * AΔ ^ (t₀ - 1) * Q ^ m) := mul_le_mul hZ hCs hCs0 (pow_nonneg hQ0 _)
        _ = Q ^ (k + m) * (A₂ * AΔ ^ (t₀ - 1)) := by rw [pow_add]; ring
        _ = Q ^ (c.t - t₀) * (A₂ * AΔ ^ (t₀ - 1)) := by congr 2; omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-! ## Sorting by heights -/

theorem fsum_ofFn {n : ℕ} (x : Fin n → α) : c.fsum (List.ofFn x) = ∑ i, c.lam (x i) := by
  unfold fsum
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem wprod_ofFn {n : ℕ} (x : Fin n → α) : c.wprod (List.ofFn x) = ∏ i, c.ω (x i) := by
  unfold wprod
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- Sorting (paper: "Reorder each list by nondecreasing heights `H₁, …, H_t`, paying a factor at
most `t!`"): the total weight of the ordered lists of `t` modes with `0 < |S| < ε` is at most
`t!` times the weight of the sorted ones. -/
theorem near_le_main :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin c.t => c.M),
        (if 0 < |∑ i, c.lam (x i)| ∧ |∑ i, c.lam (x i)| < c.ε then ∏ i, c.ω (x i) else 0) ≤
      (c.t.factorial : ℝ) * c.Main := by
  set P := Fintype.piFinset (fun _ : Fin c.t => c.M) with hP
  set F : (Fin c.t → α) → ℝ := fun x =>
    if 0 < |∑ i, c.lam (x i)| ∧ |∑ i, c.lam (x i)| < c.ε then ∏ i, c.ω (x i) else 0 with hF
  set Fs : (Fin c.t → α) → ℝ := fun x => if Monotone (c.hgt ∘ x) then F x else 0 with hFs
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    simp only [hF]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => c.ω_nonneg _
    · exact le_rfl
  have hFs0 : ∀ x, 0 ≤ Fs x := by
    intro x
    simp only [hFs]
    split_ifs
    · exact hF0 x
    · exact le_rfl
  have hperm : ∀ (x : Fin c.t → α) (σ : Equiv.Perm (Fin c.t)), F (x ∘ σ) = F x := by
    intro x σ
    simp only [hF, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => c.lam (x i)), Equiv.prod_comp σ (fun i => c.ω (x i))]
  -- step 1: each list is a permutation of a sorted one
  have h1 : ∀ x, F x ≤ ∑ σ : Equiv.Perm (Fin c.t), Fs (x ∘ σ) := by
    intro x
    set τ := Tuple.sort (c.hgt ∘ x)
    have hm : Monotone (c.hgt ∘ (x ∘ τ)) := Tuple.monotone_sort (c.hgt ∘ x)
    have : F x = Fs (x ∘ τ) := by
      simp only [hFs]
      rw [ite_eq_left hm, hperm]
    rw [this]
    exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin c.t) => Fs (x ∘ σ)) (fun σ _ => hFs0 _)
      (Finset.mem_univ τ)
  -- step 2: each permutation permutes `P`
  have h2 : ∀ σ : Equiv.Perm (Fin c.t), ∑ x ∈ P, Fs (x ∘ σ) = ∑ x ∈ P, Fs x := by
    intro σ
    refine Finset.sum_nbij' (fun x => x ∘ σ) (fun x => x ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hP, Fintype.mem_piFinset] at hx ⊢
      exact fun i => hx _
    · intro x hx
      simp only [hP, Fintype.mem_piFinset] at hx ⊢
      exact fun i => hx _
    · intro x _
      funext i
      simp
    · intro x _
      funext i
      simp
    · intro x _
      rfl
  -- step 3: sorted tuples are sorted lists
  have h3 : ∑ x ∈ P, Fs x ≤ c.Main := by
    unfold Main
    rw [lsum_eq_piFinset]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [hFs, hF]
    by_cases hm : Monotone (c.hgt ∘ x)
    · rw [ite_eq_left hm]
      by_cases hc : 0 < |∑ i, c.lam (x i)| ∧ |∑ i, c.lam (x i)| < c.ε
      · have hsorted : c.Sorted (List.ofFn x) :=
          List.pairwise_ofFn.2 fun i j hij => hm hij.le
        rw [ite_eq_left hc, ite_eq_left ⟨hsorted, by rw [c.fsum_ofFn]; exact abs_pos.1 hc.1,
          by rw [c.fsum_ofFn]; exact hc.2.le⟩, c.wprod_ofFn]
      · rw [ite_eq_right hc]
        split_ifs <;> simp [c.wprod_nonneg]
    · rw [ite_eq_right hm]
      split_ifs <;> simp [c.wprod_nonneg]
  calc ∑ x ∈ P, F x ≤ ∑ x ∈ P, ∑ σ : Equiv.Perm (Fin c.t), Fs (x ∘ σ) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ σ : Equiv.Perm (Fin c.t), ∑ x ∈ P, Fs (x ∘ σ) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin c.t), ∑ x ∈ P, Fs x := Finset.sum_congr rfl fun σ _ => h2 σ
    _ = (c.t.factorial : ℝ) * ∑ x ∈ P, Fs x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (c.t.factorial : ℝ) * c.Main :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The counting side of Lemma `cllt:sparse` in abstract form: sorting (`t!`), the zero prefix
(`t + 1` positions), eq. `cllt:jointcount` (`Q` per free term) and the compulsory cluster
(`A₂ AΔ^{t₀−1}`). -/
theorem near_le (K : ℝ) (hK : 0 ≤ K) (hBk : c.BakerBound K) (t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    (hclu : 2 * c.ε ≤ Real.exp (-c.Hmax) * Real.exp (-(K * ((4 + K) ^ t₀ * Real.log c.D))))
    (A A₂ Q AΔ : ℝ) (hA : ∀ x, c.win x (6 * Real.log c.D) ≤ A)
    (hA₂ : ∑ ν ∈ c.M, c.ω ν ≤ A₂) (hQ1 : 2 * A ≤ Q) (hQ2 : 2 * (A₂ * A) ≤ Q ^ 2)
    (hAΔ : ∀ x, c.win x ((4 + K) ^ t₀ * Real.log c.D) ≤ AΔ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin c.t => c.M),
        (if 0 < |∑ i, c.lam (x i)| ∧ |∑ i, c.lam (x i)| < c.ε then ∏ i, c.ω (x i) else 0) ≤
      (c.t.factorial : ℝ) * ((c.t + 1 : ℝ) *
        (if t₀ ≤ c.t then Q ^ (c.t - t₀) * (A₂ * AΔ ^ (t₀ - 1)) else 0)) :=
  c.near_le_main.trans (mul_le_mul_of_nonneg_left
    (c.main_le K hK hBk t₀ ht₀ hclu A A₂ Q AΔ hA hA₂ hQ1 hQ2 hAΔ) (by positivity))

end SparseCtx

end SparseB

end GelfondSarnak.LocalLaws
