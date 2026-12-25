import GelfondSarnak.Morphic.ExpandingCells
import GelfondSarnak.Morphic.NeutralIteration

/-!
# Prefix graphs in the case `ρ > 1` (Lemma d:prefix-graphs, approximation part)

Paper, subsection d:returns, Lemma d:prefix-graphs: "If `ρ > 1`, let `P_k(x)` be a depth-`k`
prefix and `Q_a^{[k]}` the prefix before the first active occurrence in `σ^k(a)`. Off the cuts
the limits `F_{z,a}(x) = lim_k ρ^{-k}(P_k(x) − Q_a^{[k]})g(S^{-k}z)` exist, are uniformly bounded,
and have uniform error `O(ρ^{-k})`." Proof: "`V_{k+1} = V_kM + Q − Q'` […] Equation
(d:prefix-error) therefore bounds consecutive normalized differences by `O(ρ^{-k-1})`."

With half-open cells the limit exists at every point of `[0, r_a)`:

* `prefVal_block_stepR`: `f_{m+1} − ρf_m = V(Mg(S^{-1}w) − ρg(w)) + (Q − Q')g` at the
  children of two active positions;
* `nval`: the normalized value `ρ^{-k}(P_k(x) − Q_a^{[k]})g(S^{-k}z)`;
  `nval_dist_le`: consecutive differences `≤ Kρ^{-k-1}`;
* `graphF`: the limit; `tendsto_nval`, `abs_nval_sub_graphF_le`: uniform error
  `Kρ^{-k}/(ρ − 1)`; `abs_graphF_sub_of_cell`: oscillation `≤ 2Kρ^{-l}/(ρ − 1)` inside
  a depth-`l` cell; `abs_graphF_le`: uniformly bounded.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

/-- One step of the iteration with a general `ρ`, at explicit children. -/
theorem prefVal_block_stepR {n : ℕ} {ζ : Fin n → ℂ} (v : Fin n → D.Letter → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (ρ : ℝ) {a b b' : D.Letter} {m π π' j₁ j₁' : ℕ}
    (hπ : (D.letterIter m a)[π]? = some b) (hπ' : (D.letterIter m a)[π']? = some b')
    (hj₁ : j₁ < (D.letterIter 1 b).length) (hj₁' : j₁' < (D.letterIter 1 b').length)
    (z : Fin n → ℂ) :
    D.prefVal (m + 1) ζ v a (D.blockStart 1 m a π + j₁) (D.blockStart 1 m a π' + j₁') z -
        ρ * D.prefVal m ζ v a π π' z =
      D.prefixDefect ρ ζ v (fun c => (D.prefixRow m a π c : ℝ) - D.prefixRow m a π' c)
          (rotZ ζ (-(m : ℤ)) z) +
        ∑ c, ((D.prefixRow 1 b j₁ c : ℝ) - D.prefixRow 1 b' j₁' c) *
          gCol v (rotZ ζ (-((m + 1 : ℕ) : ℤ)) z) c := by
  set V : D.Letter → ℝ := fun c => (D.prefixRow m a π c : ℝ) - D.prefixRow m a π' c with hVdef
  set Q : D.Letter → ℝ := fun c => (D.prefixRow 1 b j₁ c : ℝ) - D.prefixRow 1 b' j₁' c with hQdef
  have hrow : ∀ c, (D.prefixRow (m + 1) a (D.blockStart 1 m a π + j₁) c : ℝ) -
      D.prefixRow (m + 1) a (D.blockStart 1 m a π' + j₁') c =
      (∑ b'', V b'' * (D.incidence b'' c : ℝ)) + Q c := by
    intro c
    have e1 : D.prefixRow (m + 1) a (D.blockStart 1 m a π + j₁) c =
        D.prefixRow (1 + m) a (D.blockStart 1 m a π + j₁) c := by rw [Nat.add_comm]
    have e2 : D.prefixRow (m + 1) a (D.blockStart 1 m a π' + j₁') c =
        D.prefixRow (1 + m) a (D.blockStart 1 m a π' + j₁') c := by rw [Nat.add_comm]
    rw [e1, e2, D.block_prefixRow hπ hj₁.le, D.block_prefixRow hπ' hj₁'.le]
    push_cast
    rw [D.count_flatMap_letterIter_one, D.count_flatMap_letterIter_one]
    simp only [hVdef, hQdef, sub_mul, Finset.sum_sub_distrib]
    unfold prefixRow
    ring
  have hrot : rotZ ζ (-1) (rotZ ζ (-(m : ℤ)) z) = rotZ ζ (-((m + 1 : ℕ) : ℤ)) z := by
    rw [rotZ_rotZ hζ]
    congr 1
    push_cast
    ring
  have h1 : D.prefVal (m + 1) ζ v a (D.blockStart 1 m a π + j₁)
      (D.blockStart 1 m a π' + j₁') z =
      ∑ c, (∑ b'', V b'' * (D.incidence b'' c : ℝ)) *
        gCol v (rotZ ζ (-((m + 1 : ℕ) : ℤ)) z) c +
      ∑ c, Q c * gCol v (rotZ ζ (-((m + 1 : ℕ) : ℤ)) z) c := by
    unfold prefVal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hrow c]
    ring
  have h2 : D.prefVal m ζ v a π π' z = ∑ c, V c * gCol v (rotZ ζ (-(m : ℤ)) z) c := rfl
  rw [h1, h2]
  unfold prefixDefect
  rw [hrot]
  ring

/-- The bound on the one-step remainder `(Q − Q')g`. -/
theorem abs_oneStep_le {n : ℕ} {ζ : Fin n → ℂ} (v : Fin n → D.Letter → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) {b b' : D.Letter} {j₁ j₁' : ℕ} (k : ℤ) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) :
    |∑ c, ((D.prefixRow 1 b j₁ c : ℝ) - D.prefixRow 1 b' j₁' c) * gCol v (rotZ ζ k z) c| ≤
      Fintype.card D.Letter * ((∑ b, ((D.letterIter 1 b).length : ℝ)) *
        ∑ c, ∑ i, ‖v i c‖) := by
  refine abs_sum_mul_le _ _ (fun c => D.abs_prefixRow_one_sub_le c) fun c => ?_
  refine (D.abs_gCol_le_sum v c).trans ?_
  rw [norm_rotZ hζ]
  have hz1 := norm_le_one_of_mem_orbitZ hζ hz
  have hG0 : 0 ≤ ∑ c, ∑ i, ‖v i c‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith

/-- (d:prefix-error) with its Lipschitz version, as in `ReturnSpectralData`. -/
def PrefixErr (D : MorphicPresentation) (a₀ : D.Letter) (ρ : ℝ) {n : ℕ} (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ)
    (C₀ : ℝ) : Prop :=
  ∀ (k : ℕ) (a : D.Letter) (i i' : ℕ) (b b' : D.Letter),
    D.Active a₀ a → D.Active a₀ b → D.Active a₀ b' →
    (D.letterIter k a)[i]? = some b → (D.letterIter k a)[i']? = some b' →
    ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
      |D.prefixDefect ρ ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z| ≤ C₀ ∧
      |D.prefixDefect ρ ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z -
        D.prefixDefect ρ ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z'| ≤
        C₀ * ‖z - z'‖

/-- The normalized prefix value `ρ^{-k}(P_k(x) − Q_a^{[k]})g(S^{-k}z)` (cells of `Λ^k x` and of
`0`). -/
def nval (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ} (ζ : Fin n → ℂ)
    (v : Fin n → D.Letter → ℂ) (k : ℕ) (a : D.Letter) (z : Fin n → ℂ) (x : ℝ) : ℝ :=
  (ρ ^ k)⁻¹ * D.prefVal k ζ v a (D.cellIdx a₀ r k a (Λ ^ k * x)) (D.cellIdx a₀ r k a 0) z

/-- The iteration constant: `|C₀|` plus the one-step bound. -/
theorem nval_succ_sub {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (hζ : ∀ i, ‖ζ i‖ = 1) {C₀ : ℝ} (hC₀ : D.PrefixErr a₀ ρ ζ v C₀)
    {a : D.Letter} (ha : D.Active a₀ a) (k : ℕ) {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < r a) :
    |D.nval a₀ Λ r ρ ζ v (k + 1) a z x - D.nval a₀ Λ r ρ ζ v k a z x| ≤
      D.iterConst C₀ v * (ρ ^ (k + 1))⁻¹ := by
  have hΛ := hP.pos_Λ
  have hpos : ∀ m : ℕ, 0 < Λ ^ m := fun m => pow_pos hΛ m
  have hra : 0 < r a := hP.pos a ha
  -- the nesting at `Λ^{k+1}x` and at `0`
  have hy0 : 0 ≤ Λ ^ (1 + k) * x := mul_nonneg (hpos _).le hx0
  have hy1 : Λ ^ (1 + k) * x < Λ ^ (1 + k) * r a := mul_lt_mul_of_pos_left hx1 (hpos _)
  obtain ⟨b, hb, hbact, hb0, hb1, hbeq⟩ := cellIdx_block hP ha 1 k hy0 hy1
  obtain ⟨b', hb', hbact', hb0', hb1', hbeq'⟩ := cellIdx_block hP ha 1 k (y := 0) le_rfl
    (mul_pos (hpos _) hra)
  have hdiv : Λ ^ (1 + k) * x / Λ ^ 1 = Λ ^ k * x := by
    rw [pow_add, pow_one]
    field_simp
  have hdiv0 : (0 : ℝ) / Λ ^ 1 = 0 := zero_div _
  rw [hdiv] at hb hbeq hb0 hb1
  rw [hdiv0] at hb' hbeq' hb0' hb1'
  set π := D.cellIdx a₀ r k a (Λ ^ k * x) with hπ
  set π' := D.cellIdx a₀ r k a 0 with hπ'
  set j₁ := D.cellIdx a₀ r 1 b (Λ ^ (1 + k) * x - Λ ^ 1 * D.rowVal (D.prefixRow k a π) r)
    with hj₁
  set j₁' := D.cellIdx a₀ r 1 b' (0 - Λ ^ 1 * D.rowVal (D.prefixRow k a π') r) with hj₁'
  obtain ⟨β, hβ, _, _, _⟩ := cellIdx_spec hP hbact 1 hb0 hb1
  obtain ⟨β', hβ', _, _, _⟩ := cellIdx_spec hP hbact' 1 hb0' hb1'
  rw [← hj₁] at hβ
  rw [← hj₁'] at hβ'
  have hj₁lt : j₁ < (D.letterIter 1 b).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hβ
    cases hβ
  have hj₁lt' : j₁' < (D.letterIter 1 b').length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hβ'
    cases hβ'
  have hidx : D.cellIdx a₀ r (k + 1) a (Λ ^ (k + 1) * x) = D.blockStart 1 k a π + j₁ := by
    rw [Nat.add_comm k 1]
    exact hbeq
  have hidx0 : D.cellIdx a₀ r (k + 1) a 0 = D.blockStart 1 k a π' + j₁' := by
    rw [Nat.add_comm k 1]
    exact hbeq'
  have hstep := prefVal_block_stepR v hζ ρ hb hb' hj₁lt hj₁lt' z
  have hw := rotZ_mem_orbitZ hζ (-(k : ℤ)) hz
  have hd := (hC₀ k a π π' b b' ha hbact hbact' hb hb' _ hw _ hw).1
  have hE := abs_oneStep_le (D := D) v hζ (b := b) (b' := b') (j₁ := j₁) (j₁' := j₁')
    (-((k + 1 : ℕ) : ℤ)) hz
  have hρk : (ρ ^ (k + 1))⁻¹ * ρ = (ρ ^ k)⁻¹ := by
    rw [pow_succ]
    field_simp
  have heq : D.nval a₀ Λ r ρ ζ v (k + 1) a z x - D.nval a₀ Λ r ρ ζ v k a z x =
      (ρ ^ (k + 1))⁻¹ * (D.prefVal (k + 1) ζ v a (D.blockStart 1 k a π + j₁)
        (D.blockStart 1 k a π' + j₁') z - ρ * D.prefVal k ζ v a π π' z) := by
    unfold nval
    rw [hidx, hidx0, mul_sub, ← mul_assoc, hρk]
  rw [heq, hstep, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hρ _)), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr (pow_pos hρ _)).le
  refine (abs_add_le _ _).trans ?_
  unfold iterConst
  exact add_le_add (hd.trans (le_abs_self C₀)) hE

/-- At depth `0` there is one cell. -/
theorem cellIdx_zero {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {a : D.Letter} (ha : D.Active a₀ a) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < r a) :
    D.cellIdx a₀ r 0 a y = 0 := by
  refine cellIdx_eq hP ⟨a, rfl, ha, ?_, ?_⟩
  · simpa [rowVal, prefixRow] using h0
  · simp [rowVal, prefixRow, h1]

theorem nval_zero {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    (ρ : ℝ) {n : ℕ} (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) {a : D.Letter}
    (ha : D.Active a₀ a) (z : Fin n → ℂ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) :
    D.nval a₀ Λ r ρ ζ v 0 a z x = 0 := by
  unfold nval
  rw [pow_zero, pow_zero, one_mul, cellIdx_zero hP ha hx0 hx1,
    cellIdx_zero hP ha le_rfl (hP.pos a ha), D.prefVal_self]
  simp

/-- The limit graph `F_{z,a}(x)`. -/
def graphF (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter) (z : Fin n → ℂ) (x : ℝ) : ℝ :=
  limUnder atTop fun k => D.nval a₀ Λ r ρ ζ v k a z x

section Limit

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ}

theorem nval_dist_le (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) (k : ℕ) :
    dist (D.nval a₀ Λ r ρ ζ v k a z x) (D.nval a₀ Λ r ρ ζ v (k + 1) a z x) ≤
      (D.iterConst C₀ v * ρ⁻¹) * ρ⁻¹ ^ k := by
  rw [Real.dist_eq, abs_sub_comm]
  refine (nval_succ_sub hP (by linarith) hζ hC₀ ha k hz hx0 hx1).trans (le_of_eq ?_)
  rw [mul_assoc, ← pow_succ', inv_pow]

theorem tendsto_nval (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) :
    Tendsto (fun k => D.nval a₀ Λ r ρ ζ v k a z x) atTop (𝓝 (D.graphF a₀ Λ r ρ ζ v a z x)) := by
  have hr : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  exact (cauchySeq_of_le_geometric _ _ hr (nval_dist_le hP hρ hζ hC₀ ha hz hx0 hx1)).tendsto_limUnder

/-- The uniform error `Kρ^{-k}/(ρ − 1)`. -/
theorem abs_nval_sub_graphF_le (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) (k : ℕ) :
    |D.nval a₀ Λ r ρ ζ v k a z x - D.graphF a₀ Λ r ρ ζ v a z x| ≤
      D.iterConst C₀ v / (ρ - 1) * (ρ ^ k)⁻¹ := by
  have hr : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h := dist_le_of_le_geometric_of_tendsto _ _ hr
    (nval_dist_le hP hρ hζ hC₀ ha hz hx0 hx1) (tendsto_nval hP hρ hζ hC₀ ha hz hx0 hx1) k
  rw [Real.dist_eq] at h
  refine h.trans (le_of_eq ?_)
  have hρ0 : ρ ≠ 0 := by positivity
  have hρ1 : ρ - 1 ≠ 0 := by linarith
  rw [inv_pow]
  field_simp

/-- Two depths: `|f_k − f_l| ≤ 2Kρ^{-l}/(ρ − 1)` for `l ≤ k`. -/
theorem abs_nval_sub_nval_le (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) {k l : ℕ} (hlk : l ≤ k) :
    |D.nval a₀ Λ r ρ ζ v k a z x - D.nval a₀ Λ r ρ ζ v l a z x| ≤
      2 * (D.iterConst C₀ v / (ρ - 1)) * (ρ ^ l)⁻¹ := by
  have h1 := abs_nval_sub_graphF_le hP hρ hζ hC₀ ha hz hx0 hx1 k
  have h2 := abs_nval_sub_graphF_le hP hρ hζ hC₀ ha hz hx0 hx1 l
  have hK : 0 ≤ D.iterConst C₀ v / (ρ - 1) :=
    div_nonneg (D.iterConst_nonneg C₀ v) (by linarith)
  have hmono : (ρ ^ k)⁻¹ ≤ (ρ ^ l)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) l) (pow_le_pow_right₀ hρ.le hlk)
  have h3 : D.iterConst C₀ v / (ρ - 1) * (ρ ^ k)⁻¹ ≤ D.iterConst C₀ v / (ρ - 1) * (ρ ^ l)⁻¹ :=
    mul_le_mul_of_nonneg_left hmono hK
  calc _ ≤ |D.nval a₀ Λ r ρ ζ v k a z x - D.graphF a₀ Λ r ρ ζ v a z x| +
        |D.nval a₀ Λ r ρ ζ v l a z x - D.graphF a₀ Λ r ρ ζ v a z x| := by
        rw [abs_sub_comm (D.nval a₀ Λ r ρ ζ v l a z x)]
        exact abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- Inside one depth-`l` cell the graph oscillates by at most `2Kρ^{-l}/(ρ − 1)`. -/
theorem abs_graphF_sub_of_cell (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {x x' : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) (hx0' : 0 ≤ x')
    (hx1' : x' < r a) {l : ℕ}
    (hcell : D.cellIdx a₀ r l a (Λ ^ l * x) = D.cellIdx a₀ r l a (Λ ^ l * x')) :
    |D.graphF a₀ Λ r ρ ζ v a z x - D.graphF a₀ Λ r ρ ζ v a z x'| ≤
      2 * (D.iterConst C₀ v / (ρ - 1)) * (ρ ^ l)⁻¹ := by
  have h1 := abs_nval_sub_graphF_le hP hρ hζ hC₀ ha hz hx0 hx1 l
  have h2 := abs_nval_sub_graphF_le hP hρ hζ hC₀ ha hz hx0' hx1' l
  have heq : D.nval a₀ Λ r ρ ζ v l a z x = D.nval a₀ Λ r ρ ζ v l a z x' := by
    unfold nval
    rw [hcell]
  rw [heq] at h1
  calc _ ≤ |D.nval a₀ Λ r ρ ζ v l a z x' - D.graphF a₀ Λ r ρ ζ v a z x| +
        |D.nval a₀ Λ r ρ ζ v l a z x' - D.graphF a₀ Λ r ρ ζ v a z x'| := by
        rw [abs_sub_comm (D.nval a₀ Λ r ρ ζ v l a z x') (D.graphF a₀ Λ r ρ ζ v a z x)]
        exact abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- The graphs are uniformly bounded. -/
theorem abs_graphF_le (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) :
    |D.graphF a₀ Λ r ρ ζ v a z x| ≤ D.iterConst C₀ v / (ρ - 1) := by
  have h := abs_nval_sub_graphF_le hP hρ hζ hC₀ ha hz hx0 hx1 0
  rw [nval_zero hP ρ ζ v ha z hx0 hx1, zero_sub, abs_neg, pow_zero, inv_one, mul_one] at h
  exact h

end Limit

end MorphicPresentation

end

end GelfondSarnak.Morphic
