import GelfondSarnak.LocalLaws.ToolsMarkovEnd
import GelfondSarnak.Pisot.FrameExists

/-!
# The cap chain of `cllt:pmarkov` and the constants `μ_+`, `σ_+²`

Paper: Section `cllt:pmarkov` ("The word model and its variance"). For a Pisot number `β`
the reachable caps form a finite set (`caps_finite`). The cap chain has the edges
`c → c' = min(1, βc − j)` for the digits `0 ≤ j < βc`, with probability `p(c, j) = c'/(βc)`
(row sums one: `∑_{j<⌈x⌉} min(1, x − j) = x`). It is a `MarkovGraph` (`capGraph`) and it is
primitive: `0^{g₀}` takes every cap to `1`, `1` has a zero loop, and every cap is reached from
`1` by a legal word, so a common length `g₀ + max |w_c|` works (`capGraph_primitive`).

* `pllt_capConstants_exist`: the constants `μ_+, σ_+²` of (cllt:pvariance) exist
  (`a:markov-moments` data from `exists_poissonData`);
* `pllt_capConstants_iff`: `PlltCapConstants β μ σsq` is the Poisson data of `capGraph` with the
  reward `g(c, j) = j`;
* `pllt_mu_pos`, `pllt_sigma_pos`: `μ_+ > 0` (a digit one is possible at the cap `1`, and every
  state has positive stationary mass) and `σ_+² > 0` (otherwise every edge increment vanishes,
  and the zero loop at `1` would give `μ_+ = 0`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

/-! ### Row sums -/

theorem sum_range_ceil_min (x : ℝ) (hx : 0 < x) :
    ∑ j ∈ range ⌈x⌉₊, min 1 (x - j) = x := by
  obtain ⟨M, hM⟩ : ∃ M, ⌈x⌉₊ = M + 1 := ⟨⌈x⌉₊ - 1, by have := Nat.ceil_pos.2 hx; omega⟩
  have h1 : (M : ℝ) < x := by
    have := Nat.ceil_lt_add_one hx.le
    have h2 : ((M + 1 : ℕ) : ℝ) < x + 1 := hM ▸ this
    push_cast at h2
    by_contra hc
    push Not at hc
    have : ⌈x⌉₊ ≤ M := Nat.ceil_le.2 hc
    omega
  have h2 : x ≤ (M : ℝ) + 1 := by
    have := Nat.le_ceil x
    rw [hM] at this
    push_cast at this
    exact this
  rw [hM, Finset.sum_range_succ]
  have hterm : ∀ j ∈ range M, min 1 (x - j) = 1 := by
    intro j hj
    have : (j : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.1 hj
    exact min_eq_left (by linarith)
  rw [Finset.sum_congr rfl hterm, min_eq_right (by linarith)]
  simp

theorem capProb_pos {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {j : ℕ} (hj : j < ⌈β * c⌉₊) :
    0 < capProb β c j := by
  have hj' : (j : ℝ) < β * c := Nat.lt_ceil.1 hj
  exact div_pos (capStep_mem hj').1 (mul_pos hβ hc)

theorem sum_capProb {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∑ j ∈ range ⌈β * c⌉₊, capProb β c j = 1 := by
  unfold capProb capStep
  rw [← Finset.sum_div, sum_range_ceil_min _ (mul_pos hβ hc), div_self (mul_pos hβ hc).ne']

/-! ### The cap graph -/

section Graph

variable {β : ℝ} (hP : IsPisot β)

/-- The finite set `K` of reachable caps. -/
def capSet : Finset ℝ :=
  letI : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  (caps_finite hP).toFinset

theorem mem_capSet {c : ℝ} : c ∈ capSet hP ↔ c ∈ caps β := Set.Finite.mem_toFinset _

theorem coe_capSet : (capSet hP : Set ℝ) = caps β := Set.Finite.coe_toFinset _

/-- The vertices: the reachable caps. -/
abbrev CapV : Type := ↥(capSet hP)

/-- The edges: a cap and a legal digit `j < ⌈βc⌉`. -/
abbrev CapE : Type := Σ c : CapV hP, Fin ⌈β * (c : ℝ)⌉₊

theorem capV_mem (c : CapV hP) : (c : ℝ) ∈ caps β := (mem_capSet hP).1 c.2

theorem capV_pos (c : CapV hP) : 0 < (c : ℝ) := (caps_mem (capV_mem hP c)).1

theorem capV_le_one (c : CapV hP) : (c : ℝ) ≤ 1 := (caps_mem (capV_mem hP c)).2

theorem capStep_mem_capSet (c : CapV hP) (j : Fin ⌈β * (c : ℝ)⌉₊) :
    capStep β c j ∈ capSet hP := by
  rw [mem_capSet]
  have hj : ((j : ℕ) : ℝ) < β * c := Nat.lt_ceil.1 j.2
  have := capAfter_mem_caps (capV_mem hP c) (u := [(j : ℕ)]) ⟨hj, trivial⟩
  simpa [capAfter_cons, capAfter_nil] using this

instance : Nonempty (CapV hP) := ⟨⟨1, (mem_capSet hP).2 (one_mem_caps β)⟩⟩

/-- The vertex `1`. -/
def capOne : CapV hP := ⟨1, (mem_capSet hP).2 (one_mem_caps β)⟩

theorem sum_capE_fiber {M : Type} [AddCommMonoid M] (c : CapV hP) (f : CapE hP → M) :
    ∑ e ∈ Finset.univ.filter (fun e : CapE hP => e.1 = c), f e =
      ∑ j : Fin ⌈β * (c : ℝ)⌉₊, f ⟨c, j⟩ := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun j _ => if_neg hb
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- Paper: Section `cllt:pmarkov`. The cap chain as a finite graph with edge probabilities
`p(c, j) = min(1, βc − j)/(βc)`. -/
def capGraph : MarkovGraph (CapV hP) (CapE hP) where
  src e := e.1
  tgt e := ⟨capStep β e.1 e.2, capStep_mem_capSet hP e.1 e.2⟩
  prob e := capProb β e.1 e.2
  prob_pos e := capProb_pos (by linarith [hP.2.1]) (capV_pos hP e.1) e.2.2
  row_sum c := by
    rw [sum_capE_fiber hP c (fun e => capProb β e.1 e.2)]
    rw [Fin.sum_univ_eq_sum_range (fun j => capProb β c j)]
    exact sum_capProb (by linarith [hP.2.1]) (capV_pos hP c)

/-- The reward `g(c, j) = j`. -/
def capReward : CapE hP → ℝ := fun e => ((e.2 : ℕ) : ℝ)

theorem capGraph_fiber {M : Type} [AddCommMonoid M] (c : CapV hP) (f : CapE hP → M) :
    ∑ e ∈ Finset.univ.filter (fun e => (capGraph hP).src e = c), f e =
      ∑ j : Fin ⌈β * (c : ℝ)⌉₊, f ⟨c, j⟩ :=
  sum_capE_fiber hP c f

theorem capGraph_mat (c c' : CapV hP) :
    (capGraph hP).mat c c' = capTrans β c c' := by
  classical
  unfold MarkovGraph.mat capTrans
  rw [← Finset.filter_filter, Finset.sum_filter, capGraph_fiber hP c,
    ← Fin.sum_univ_eq_sum_range (fun j => if capStep β c j = c' then capProb β c j else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : capStep β c j = c'
  · rw [if_pos (Subtype.ext hj), if_pos hj]
    rfl
  · rw [if_neg (fun h => hj (congrArg Subtype.val h)), if_neg hj]

theorem capGraph_rowMean (c : CapV hP) :
    (capGraph hP).rowMean (capReward hP) c = capMean β c := by
  unfold MarkovGraph.rowMean capMean
  rw [capGraph_fiber hP c (fun e => (capGraph hP).prob e * capReward hP e)]
  exact Fin.sum_univ_eq_sum_range (fun j => capProb β c j * (j : ℝ)) _

theorem capGraph_var (c : CapV hP) (μ : ℝ) (h : CapV hP → ℝ) (h' : ℝ → ℝ)
    (hh : ∀ c : CapV hP, h c = h' c) :
    ∑ e ∈ Finset.univ.filter (fun e => (capGraph hP).src e = c),
        (capGraph hP).prob e * (capReward hP e - μ + h ((capGraph hP).tgt e) - h c) ^ 2 =
      ∑ j ∈ range ⌈β * (c : ℝ)⌉₊,
        capProb β c j * ((j : ℝ) - μ + h' (capStep β c j) - h' c) ^ 2 := by
  rw [capGraph_fiber hP c (fun e => (capGraph hP).prob e *
    (capReward hP e - μ + h ((capGraph hP).tgt e) - h c) ^ 2)]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => capProb β c j * ((j : ℝ) - μ + h' (capStep β c j) - h' c) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [capGraph, capReward, hh]

/-! ### Primitivity -/

theorem capGraph_pos_edge (c : CapV hP) (j : Fin ⌈β * (c : ℝ)⌉₊) :
    0 < (capGraph hP).mat c ⟨capStep β c j, capStep_mem_capSet hP c j⟩ := by
  classical
  unfold MarkovGraph.mat
  refine lt_of_lt_of_le ((capGraph hP).prob_pos ⟨c, j⟩) ?_
  refine Finset.single_le_sum (f := (capGraph hP).prob) (fun e _ => ((capGraph hP).prob_pos e).le)
    ?_
  simp [capGraph]

theorem capGraph_pow_pos (u : List ℕ) :
    ∀ c : CapV hP, ∀ hu : LegalFrom β c u,
      0 < ((capGraph hP).mat ^ u.length) c
        ⟨capAfter β c u, (mem_capSet hP).2 (capAfter_mem_caps (capV_mem hP c) hu)⟩ := by
  have hstoch := (capGraph hP).isStochMat_mat
  induction u with
  | nil => intro c _; simp [capAfter_nil]
  | cons j u ih =>
    intro c hu
    have hj : j < ⌈β * (c : ℝ)⌉₊ := Nat.lt_ceil.2 hu.1
    set c' : CapV hP := ⟨capStep β c j, capStep_mem_capSet hP c ⟨j, hj⟩⟩ with hc'
    have h1 := capGraph_pos_edge hP c ⟨j, hj⟩
    have h2 := ih c' hu.2
    rw [List.length_cons, pow_succ', Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos h1 h2) ?_
    refine Finset.single_le_sum (f := fun k => (capGraph hP).mat c k *
      ((capGraph hP).mat ^ u.length) k _) (fun k _ => mul_nonneg ((capGraph hP).mat_nonneg _ _)
        ((hstoch.pow _).1 _ _)) (Finset.mem_univ c') |>.trans_eq' ?_
    simp only [capAfter_cons]
    rfl

/-- Paper: Section `cllt:pmarkov`, "The chain is primitive". -/
theorem capGraph_primitive : (capGraph hP).Primitive := by
  classical
  have hβ1 : (1 : ℝ) ≤ β := hP.2.1.le
  -- witness words for every cap
  have hw : ∀ c : CapV hP, ∃ w : List ℕ, Legal β w ∧ capAfter β 1 w = c :=
    fun c => capV_mem hP c
  choose w hwl hwc using hw
  set Lm : ℕ := Finset.univ.sup fun c => (w c).length with hLm
  refine ⟨g0 β + Lm, fun i j => ?_⟩
  set u : List ℕ := List.replicate (g0 β) 0 ++ List.replicate (Lm - (w j).length) 0 ++ w j
    with hu
  have hle : (w j).length ≤ Lm := Finset.le_sup (f := fun c => (w c).length) (Finset.mem_univ j)
  have hlen : u.length = g0 β + Lm := by simp [hu]; omega
  have hi0 := capV_pos hP i
  have hi1 := capV_le_one hP i
  have hcap1 : capAfter β i (List.replicate (g0 β) 0) = 1 := by
    rw [capAfter_zeros hβ1 hi0.le hi1]
    exact min_eq_left (g0_spec hP i (capV_mem hP i))
  have hcap2 : capAfter β 1 (List.replicate (Lm - (w j).length) 0) = 1 := by
    rw [capAfter_zeros hβ1 zero_le_one le_rfl, mul_one]
    exact min_eq_left (one_le_pow₀ hβ1)
  have hlegal : LegalFrom β i u := by
    rw [hu, legalFrom_append, legalFrom_append, hcap1]
    refine ⟨⟨legalFrom_zeros (by linarith) hi0 _, legalFrom_zeros (by linarith) one_pos _⟩, ?_⟩
    rw [capAfter_append, hcap1, hcap2]
    exact hwl j
  have hcap : capAfter β i u = j := by
    rw [hu, capAfter_append, capAfter_append, hcap1, hcap2, hwc j]
  have := capGraph_pow_pos hP u i hlegal
  rw [hlen] at this
  convert this using 2
  exact Subtype.ext hcap.symm

/-! ### The constants -/

open Classical in
/-- `PlltCapConstants β μ σsq` is the Poisson data of the cap graph with the reward `j`. -/
theorem pllt_capConstants_iff (μ σsq : ℝ) :
    PlltCapConstants β μ σsq ↔
      ∃ π h : CapV hP → ℝ, (capGraph hP).IsPoissonData (capReward hP) π h μ σsq := by
  constructor
  · rintro ⟨K, π, h, hK, hπ0, hπ1, hπP, hμ, hh, hπh, hσ⟩
    have hKe : K = capSet hP := Finset.coe_injective (by rw [hK, coe_capSet])
    subst hKe
    refine ⟨fun c => π c, fun c => h c, fun c => hπ0 c c.2, ?_, fun c' => ?_, ?_, fun c => ?_,
      ?_, ?_⟩
    · rw [← hπ1]
      exact Finset.sum_coe_sort (capSet hP) π
    · have := hπP c' c'.2
      dsimp only
      rw [← this, ← Finset.sum_coe_sort (capSet hP)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [capGraph_mat]
    · rw [hμ, ← Finset.sum_coe_sort (capSet hP)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [capGraph_rowMean]
    · have := hh c c.2
      dsimp only
      rw [capGraph_rowMean, ← this, ← Finset.sum_coe_sort (capSet hP)
        (fun c' => capTrans β c c' * h c')]
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [capGraph_mat]
    · rw [← hπh]
      exact Finset.sum_coe_sort (capSet hP) (fun c => π c * h c)
    · rw [hσ, ← Finset.sum_coe_sort (capSet hP)]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only
      rw [capGraph_var hP c μ (fun c => h c) h (fun _ => rfl)]
  · rintro ⟨π, h, hπ0, hπ1, hπP, hμ, hh, hπh, hσ⟩
    set π' : ℝ → ℝ := fun c => if hc : c ∈ capSet hP then π ⟨c, hc⟩ else 0 with hπ'
    set h' : ℝ → ℝ := fun c => if hc : c ∈ capSet hP then h ⟨c, hc⟩ else 0 with hh'
    have hπc : ∀ c : CapV hP, π' c = π c := fun c => by simp [hπ', c.2]
    have hhc : ∀ c : CapV hP, h' c = h c := fun c => by simp [hh', c.2]
    have hsum : ∀ f : ℝ → ℝ, ∑ c ∈ capSet hP, f c = ∑ c : CapV hP, f c := fun f =>
      (Finset.sum_coe_sort (capSet hP) f).symm
    refine ⟨capSet hP, π', h', coe_capSet hP, fun c hc => ?_, ?_, fun c' hc' => ?_, ?_,
      fun c hc => ?_, ?_, ?_⟩
    · simp only [hπ', hc, dif_pos]
      exact hπ0 _
    · rw [hsum]
      simp only [hπc]
      exact hπ1
    · rw [hsum]
      have := hπP ⟨c', hc'⟩
      simp only [hπc]
      rw [show π' c' = π ⟨c', hc'⟩ by simp [hπ', hc'], ← this]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [capGraph_mat]
    · rw [hμ, hsum]
      simp only [hπc]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [capGraph_rowMean]
    · have := hh ⟨c, hc⟩
      rw [show h' c = h ⟨c, hc⟩ by simp [hh', hc], hsum, capGraph_rowMean] at *
      rw [← this]
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [capGraph_mat, hhc]
    · rw [hsum]
      simp only [hπc, hhc]
      exact hπh
    · rw [hσ, hsum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hπc, capGraph_var hP c μ h h' (fun c => (hhc c).symm)]

include hP in
/-- Paper: Section `cllt:pmarkov`. The constants `μ_+, σ_+²` of (cllt:pvariance) exist. -/
theorem pllt_capConstants_exist : ∃ μ σsq : ℝ, PlltCapConstants β μ σsq := by
  obtain ⟨π, h, μ, v, hd⟩ := (capGraph hP).exists_poissonData (capGraph_primitive hP)
    (capReward hP)
  exact ⟨μ, v, (pllt_capConstants_iff hP μ v).2 ⟨π, h, hd⟩⟩

theorem zero_lt_ceil_capOne : 0 < ⌈β * ((capOne hP : CapV hP) : ℝ)⌉₊ := by
  apply Nat.lt_ceil.2
  have : (0 : ℝ) < β := by linarith [hP.2.1]
  simpa [capOne] using this

theorem one_lt_ceil_capOne : 1 < ⌈β * ((capOne hP : CapV hP) : ℝ)⌉₊ := by
  apply Nat.lt_ceil.2
  simpa [capOne] using hP.2.1

/-- The zero loop at the cap `1`. -/
noncomputable def capZeroEdge : CapE hP := ⟨capOne hP, ⟨0, zero_lt_ceil_capOne hP⟩⟩

/-- The digit one at the cap `1`. -/
noncomputable def capOneEdge : CapE hP := ⟨capOne hP, ⟨1, one_lt_ceil_capOne hP⟩⟩

theorem capOne_loop : (capGraph hP).tgt (capZeroEdge hP) = capOne hP := by
  apply Subtype.ext
  simp only [capGraph, capZeroEdge, capOne, capStep, Nat.cast_zero, sub_zero, mul_one]
  exact min_eq_left hP.2.1.le

include hP in
/-- Paper: Section `cllt:pmarkov`, "Since a digit one is possible at state 1, `μ_+ > 0`". -/
theorem pllt_mu_pos {μ σsq : ℝ} (hc : PlltCapConstants β μ σsq) : 0 < μ := by
  obtain ⟨π, h, hd⟩ := (pllt_capConstants_iff hP μ σsq).1 hc
  obtain ⟨hπ0, hπ1, hπP, hμ, -, -, -⟩ := hd
  obtain ⟨N, hN⟩ := capGraph_primitive hP
  have hpos := stationary_pos (capGraph hP).isStochMat_mat hπ0 hπ1 hπP hN
  rw [hμ]
  have hmean : ∀ c : CapV hP, 0 ≤ (capGraph hP).rowMean (capReward hP) c := fun c =>
    Finset.sum_nonneg fun e _ => mul_nonneg ((capGraph hP).prob_pos e).le (Nat.cast_nonneg _)
  have hmean1 : 0 < (capGraph hP).rowMean (capReward hP) (capOne hP) := by
    unfold MarkovGraph.rowMean
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun e => (capGraph hP).prob e *
      capReward hP e) (fun e _ => mul_nonneg ((capGraph hP).prob_pos e).le (Nat.cast_nonneg _))
      (Finset.mem_filter.2 ⟨Finset.mem_univ (capOneEdge hP), rfl⟩))
    simp only [capReward, capOneEdge, Nat.cast_one, mul_one]
    exact (capGraph hP).prob_pos _
  calc 0 < π (capOne hP) * (capGraph hP).rowMean (capReward hP) (capOne hP) :=
        mul_pos (hpos _) hmean1
    _ ≤ ∑ c, π c * (capGraph hP).rowMean (capReward hP) c :=
        Finset.single_le_sum (f := fun c => π c * (capGraph hP).rowMean (capReward hP) c)
          (fun c _ => mul_nonneg (hπ0 c) (hmean c)) (Finset.mem_univ _)

include hP in
/-- Paper: Section `cllt:pmarkov`, "If `σ_+² = 0`, every edge increment vanishes; the zero loop
at 1 then gives `μ_+ = 0`, a contradiction." -/
theorem pllt_sigma_pos {μ σsq : ℝ} (hc : PlltCapConstants β μ σsq) : 0 < σsq := by
  have hμ := pllt_mu_pos hP hc
  obtain ⟨π, h, hd⟩ := (pllt_capConstants_iff hP μ σsq).1 hc
  have hv0 : 0 ≤ σsq := by
    obtain ⟨hπ0, -, -, -, -, -, hv⟩ := hd
    rw [hv]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ0 i) (Finset.sum_nonneg fun e _ =>
      mul_nonneg ((capGraph hP).prob_pos e).le (sq_nonneg _))
  rcases eq_or_lt_of_le hv0 with h0 | h0
  · exfalso
    have hall := ((capGraph hP).variance_eq_zero_iff (capGraph_primitive hP) hd).1 h0.symm
    have := hall (capZeroEdge hP)
    rw [capOne_loop hP] at this
    simp only [capReward, capZeroEdge, Nat.cast_zero, zero_sub, capGraph, sub_self] at this
    linarith
  · exact h0

end Graph

end GelfondSarnak.LocalLaws
