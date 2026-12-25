import GelfondSarnak.LocalLaws.BlockMarkovA

/-!
# The Markov model on legal `m`-words (second part): `BlockMarkovStatement`

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-markov`:
* `blockPi_unique`, `blockPoisson_unique` (from `primitive_osc`, `stationary_conv`);
* `blockPoissonData`: `π, h, μ, v` are the `a:markov-moments` data of the block graph;
* `blockMart` (cllt:blockmart), `blockVar_formula` (`v = π(h² − (Mh)²)`);
* `blockIso_eq_zero_of`: a coboundary `F − β` along the edges kills every isolated score
  (windows of a finite legal word form a closed walk through `0^m`);
* `blockVar_pos`, `blockMu_pos` under the span condition;
* `blockMarkov_holds : BlockMarkovStatement`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio
open Classical

/-! ### Uniqueness of `π` and of the Poisson solution -/

/-- The zero word `0^m`. -/
def blockZero (m : ℕ) : BlockState m :=
  ⟨fun _ => 0, (mem_blockStates _).2 ⟨fun _ => by norm_num, fun _ _ _ h => by simp at h⟩⟩

instance (m : ℕ) : Nonempty (BlockState m) := ⟨blockZero m⟩

lemma blockM_prim {m : ℕ} (hm : 1 ≤ m) : ∃ N : ℕ, ∀ i j, 0 < (blockM m ^ N) i j :=
  ⟨2 * m, blockM_pow_pos hm⟩

lemma blockGraph_primitive {m : ℕ} (hm : 1 ≤ m) : (blockGraph m hm).Primitive := by
  refine ⟨2 * m, fun i j => ?_⟩
  rw [blockGraph_mat]; exact blockM_pow_pos hm i j

/-- `π` is the only stationary probability vector. -/
lemma blockPi_unique {m : ℕ} (hm : 1 ≤ m) (p : BlockState m → ℝ) (hp0 : ∀ u, 0 ≤ p u)
    (hp1 : ∑ u, p u = 1) (hpP : ∀ u', ∑ u, p u * blockM m u u' = p u') : p = blockPi m := by
  obtain ⟨c, θ, hc, hθ0, hθ1, hosc⟩ := primitive_osc (blockM_stoch hm) (blockM_prim hm)
  have h1 := stationary_conv hp0 hp1 hpP hosc
  have h2 := stationary_conv (fun u => (blockPi_pos u).le) (blockPi_sum hm) (blockPi_stat hm) hosc
  funext j
  have : |p j - blockPi m j| ≤ 0 := by
    refine le_zero_of_le_geometric hθ0.le hθ1 (C := 2 * c) fun n => ?_
    have a1 := h1 n (blockZero m) j
    have a2 := h2 n (blockZero m) j
    calc |p j - blockPi m j| ≤ |(blockM m ^ n) (blockZero m) j - p j| +
          |(blockM m ^ n) (blockZero m) j - blockPi m j| := by
          rw [abs_sub_comm ((blockM m ^ n) (blockZero m) j) (p j)]
          exact abs_sub_le _ _ _
      _ ≤ 2 * c * θ ^ n := by linarith
  have := abs_nonpos_iff.1 this
  linarith

lemma blockM_pow_mulVec {m : ℕ} (d : BlockState m → ℝ) (hd : (blockM m).mulVec d = d) :
    ∀ n, (blockM m ^ n).mulVec d = d := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hd, ih]

/-- The Poisson solution is unique. -/
lemma blockPoisson_unique {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (h h' : BlockState m → ℝ)
    (hh : BlockPoissonSol m F h) (hh' : BlockPoissonSol m F h') : h = h' := by
  obtain ⟨c, θ, hc, hθ0, hθ1, hosc⟩ := primitive_osc (blockM_stoch hm) (blockM_prim hm)
  have h2 := stationary_conv (fun u => (blockPi_pos u).le) (blockPi_sum hm) (blockPi_stat hm) hosc
  set d := h - h' with hd
  have hMd : (blockM m).mulVec d = d := by
    funext u
    have e1 := hh.1 u; have e2 := hh'.1 u
    rw [hd, Matrix.mulVec_sub]
    simp only [Pi.sub_apply]; linarith
  have hπd : ∑ u, blockPi m u * d u = 0 := by
    simp only [hd, Pi.sub_apply, mul_sub, sum_sub_distrib, hh.2, hh'.2, sub_zero]
  funext k
  have hk : |d k| ≤ 0 := by
    refine le_zero_of_le_geometric hθ0.le hθ1 (C := c * ∑ j, |d j|) fun n => ?_
    have e := congrFun (blockM_pow_mulVec d hMd n) k
    have : d k = ∑ j, ((blockM m ^ n) k j - blockPi m j) * d j := by
      rw [← e]
      simp only [Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib, hπd, sub_zero]
    rw [this]
    calc |∑ j, ((blockM m ^ n) k j - blockPi m j) * d j|
        ≤ ∑ j, |((blockM m ^ n) k j - blockPi m j) * d j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, c * θ ^ n * |d j| := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (h2 n k j) (abs_nonneg _)
      _ = c * (∑ j, |d j|) * θ ^ n := by
          rw [mul_sum, sum_mul]; exact sum_congr rfl fun j _ => by ring
  have := abs_nonpos_iff.1 hk
  have e : d k = h k - h' k := rfl
  linarith

/-! ### The Poisson data -/

lemma blockReward_rowMean {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (i : BlockState m) :
    (blockGraph m hm).rowMean (blockReward F (blockGraph m hm)) i = F i.1 := by
  unfold MarkovGraph.rowMean blockReward
  have : ∀ e ∈ univ.filter (fun e => (blockGraph m hm).src e = i),
      (blockGraph m hm).prob e * (F ((blockGraph m hm).src e).1 : ℝ) =
        (blockGraph m hm).prob e * (F i.1 : ℝ) := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    rw [he]
  rw [sum_congr rfl this, ← sum_mul, (blockGraph m hm).row_sum i, one_mul]

lemma blockMu_eq {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) :
    blockMu m F = ∑ i, blockPi m i *
      (blockGraph m hm).rowMean (blockReward F (blockGraph m hm)) i := by
  unfold blockMu; simp only [blockReward_rowMean]

lemma blockPoisson_exists {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) :
    ∃ h, BlockPoissonSol m F h := by
  obtain ⟨π₀, h₀, μ₀, v₀, hd⟩ := (blockGraph m hm).exists_poissonData (blockGraph_primitive hm)
    (blockReward F (blockGraph m hm))
  obtain ⟨hπ0, hπ1, hπP, hμ, hpe, hπh, -⟩ := hd
  rw [blockGraph_mat] at hπP hpe
  have hπ : π₀ = blockPi m := blockPi_unique hm π₀ hπ0 hπ1 hπP
  subst hπ
  rw [← blockMu_eq hm] at hμ
  subst hμ
  refine ⟨h₀, fun u => ?_, hπh⟩
  have := hpe u
  rw [blockReward_rowMean] at this
  simpa [Matrix.mulVec, dotProduct] using this

lemma blockPoisson_spec {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) :
    BlockPoissonSol m F (blockPoisson m F) :=
  Classical.epsilon_spec (blockPoisson_exists hm F)

/-- Paper: cllt:blockvariance as the `a:markov-moments` variance. -/
lemma blockVar_eq {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) :
    blockVar m F = ∑ i, blockPi m i * ∑ e ∈ univ.filter (fun e => (blockGraph m hm).src e = i),
      (blockGraph m hm).prob e * (blockReward F (blockGraph m hm) e - blockMu m F +
        blockPoisson m F ((blockGraph m hm).tgt e) - blockPoisson m F i) ^ 2 := by
  set G := blockGraph m hm
  set h := blockPoisson m F
  have hP := (blockPoisson_spec hm F).1
  unfold blockVar
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  have hfib := G.sum_edges_fiber' i fun e j => blockPi m i * (G.prob e *
    (blockReward F G e - blockMu m F + h j - h i) ^ 2)
  rw [← hfib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, mul_assoc]
  congr 1
  have hmat := congrFun (congrFun (blockGraph_mat hm) i) j
  rw [← hmat]
  unfold MarkovGraph.mat
  rw [sum_mul]
  refine sum_congr rfl fun e he => ?_
  simp only [mem_filter, mem_univ, true_and] at he
  congr 1
  have : blockReward F G e = F i.1 := by unfold blockReward; rw [he.1]
  rw [this]
  have := hP i
  congr 1; linarith

lemma blockPoissonData {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) :
    (blockGraph m hm).IsPoissonData (blockReward F (blockGraph m hm)) (blockPi m)
      (blockPoisson m F) (blockMu m F) (blockVar m F) := by
  have hP := blockPoisson_spec hm F
  refine ⟨fun u => (blockPi_pos u).le, blockPi_sum hm, fun j => ?_, blockMu_eq hm F, fun i => ?_,
    hP.2, blockVar_eq hm F⟩
  · rw [blockGraph_mat]; exact blockPi_stat hm j
  · rw [blockGraph_mat, blockReward_rowMean]
    have := hP.1 i
    simpa [Matrix.mulVec, dotProduct] using this

/-! ### Martingale and variance identities -/

lemma blockMart {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (y : ℕ → BlockState m) (t : ℕ) :
    ∑ i ∈ range t, ((F (y i).1 : ℝ) - blockMu m F) =
      blockPoisson m F (y 0) - blockPoisson m F (y t) +
        ∑ i ∈ range t, (blockPoisson m F (y (i + 1)) -
          (blockM m).mulVec (blockPoisson m F) (y i)) := by
  have hP := (blockPoisson_spec hm F).1
  have e1 : ∀ i, (F (y i).1 : ℝ) - blockMu m F =
      (blockPoisson m F (y i) - blockPoisson m F (y (i + 1))) +
        (blockPoisson m F (y (i + 1)) - (blockM m).mulVec (blockPoisson m F) (y i)) := by
    intro i; have := hP (y i); linarith
  rw [sum_congr rfl fun i _ => e1 i, sum_add_distrib, sum_range_sub']

lemma blockVar_formula {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) :
    blockVar m F = ∑ u, blockPi m u *
      (blockPoisson m F u ^ 2 - (blockM m).mulVec (blockPoisson m F) u ^ 2) := by
  set h := blockPoisson m F
  set a := (blockM m).mulVec h
  unfold blockVar
  have hrow := blockM_row hm
  have hstat := blockPi_stat hm
  have e1 : ∀ i, ∑ j, blockPi m i * blockM m i j * (h j - a i) ^ 2 =
      blockPi m i * (∑ j, blockM m i j * h j ^ 2) - blockPi m i * a i ^ 2 := by
    intro i
    have ha : a i = ∑ j, blockM m i j * h j := rfl
    have : ∀ j, blockPi m i * blockM m i j * (h j - a i) ^ 2 =
        blockPi m i * (blockM m i j * h j ^ 2) - 2 * blockPi m i * a i * (blockM m i j * h j) +
          blockPi m i * a i ^ 2 * blockM m i j := fun j => by ring
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ← ha, hrow i]
    ring
  rw [sum_congr rfl fun i _ => e1 i, sum_sub_distrib]
  have e2 : ∑ i, blockPi m i * ∑ j, blockM m i j * h j ^ 2 = ∑ j, blockPi m j * h j ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← hstat j, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [e2, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by ring

/-! ### Isolated scores along windows -/

/-- The window `(w_i, …, w_{i+m-1})` of a word indexed by `ℤ`. -/
def blockZWin (m : ℕ) (w : ℤ → ℕ) (i : ℤ) : Fin m → ℕ := fun t => w (i + t)

lemma blockZWin_legal {m : ℕ} {w : ℤ → ℕ} (hw : FibFinWord w) (i : ℤ) :
    BlockLegalWord (blockZWin m w i) := by
  refine ⟨fun t => hw.1 _, fun t t' ht => ?_⟩
  unfold blockZWin
  have : i + ((t' : ℕ) : ℤ) = i + ((t : ℕ) : ℤ) + 1 := by rw [ht]; push_cast; ring
  rw [this]; exact hw.2.1 _

lemma blockZWin_edge {m : ℕ} (hm : 1 ≤ m) {w : ℤ → ℕ} (hw : FibFinWord w) (i : ℤ) :
    BlockEdge (blockZWin m w i) (blockZWin m w (i + 1)) := by
  refine ⟨fun t t' ht => ?_, ?_⟩
  · unfold blockZWin; congr 1; rw [ht]; push_cast; ring
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [blockLast_succ, blockLast_succ]
    unfold blockZWin
    have : i + 1 + ((Fin.last n : ℕ) : ℤ) = i + ((Fin.last n : ℕ) : ℤ) + 1 := by ring
    rw [this]; exact hw.2.1 _

/-- If `F - β` is a coboundary `H(u) - H(u')` along the edges, every isolated score vanishes. -/
lemma blockIso_eq_zero_of {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (H : BlockState m → ℝ)
    (hedge : ∀ u u' : BlockState m, BlockEdge u.1 u'.1 →
      ((F u.1 : ℝ) - blockBeta m F) = H u - H u') (w : ℤ → ℕ) (hw : FibFinWord w) :
    blockIso m F w = 0 := by
  obtain ⟨hw1, hw2, hfin⟩ := hw
  set R : ℕ := (hfin.toFinset.sup fun i => i.natAbs) + 1 with hR
  have hsupp : ∀ i, w i ≠ 0 → -(R : ℤ) < i ∧ i < R := by
    intro i hi
    have hmem : i ∈ hfin.toFinset := by simpa using hi
    have h0 : i.natAbs ≤ hfin.toFinset.sup fun i => i.natAbs :=
      le_sup (f := fun i : ℤ => i.natAbs) hmem
    have hlt : i.natAbs < R := by rw [hR]; omega
    rcases Int.natAbs_eq i with h | h <;> constructor <;> omega
  set a : ℤ := -(R : ℤ) - m with ha
  set N : ℕ := 2 * R + m with hN
  set win : ℤ → BlockState m := fun i =>
    ⟨blockZWin m w i, (mem_blockStates _).2 (blockZWin_legal ⟨hw1, hw2, hfin⟩ i)⟩ with hwin
  have hzero : ∀ i : ℤ, (i + m ≤ -(R : ℤ) ∨ (R : ℤ) ≤ i) → blockZWin m w i = fun _ => 0 := by
    intro i hi
    funext t
    unfold blockZWin
    by_contra hne
    have := hsupp _ hne
    have ht := t.2
    omega
  set f : ℤ → ℤ := fun i => F (fun t : Fin m => w (i + t)) - blockBeta m F with hf
  have hfz : ∀ i : ℤ, (i + m ≤ -(R : ℤ) ∨ (R : ℤ) ≤ i) → f i = 0 := by
    intro i hi
    simp only [hf]
    have := hzero i hi
    unfold blockZWin at this
    rw [this]; unfold blockBeta; ring
  have hsub : Function.support f ⊆ ↑((range N).image fun k : ℕ => a + (k : ℤ)) := by
    intro i hi
    rw [Function.mem_support] at hi
    have h1 : ¬ (i + m ≤ -(R : ℤ) ∨ (R : ℤ) ≤ i) := fun h => hi (hfz i h)
    push Not at h1
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨(i - a).toNat, ?_, ?_⟩ <;> omega
  unfold blockIso
  change ∑ᶠ i : ℤ, f i = 0
  rw [finsum_eq_sum_of_support_subset f hsub, sum_image (by intro x _ y _ e; simp at e; omega)]
  have hcast : ((∑ k ∈ range N, f (a + k) : ℤ) : ℝ) = 0 := by
    push_cast
    have e : ∀ k ∈ range N, (f (a + k) : ℝ) = H (win (a + k)) - H (win (a + (k + 1 : ℕ))) := by
      intro k _
      have := hedge (win (a + k)) (win (a + (k + 1 : ℕ)))
        (by
          have := blockZWin_edge hm ⟨hw1, hw2, hfin⟩ (a + k)
          simp only [hwin]
          rwa [show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring])
      simp only [hf, hwin] at this ⊢
      push_cast at this ⊢
      unfold blockZWin at this
      exact this
    rw [sum_congr rfl e, sum_range_sub' (fun k : ℕ => H (win (a + k)))]
    have e0 : win (a + ((0 : ℕ) : ℤ)) = win (a + (N : ℤ)) := by
      simp only [hwin]
      congr 1
      rw [hzero _ (Or.inl (by omega)), hzero _ (Or.inr (by omega))]
    rw [e0, sub_self]
  exact_mod_cast hcast

lemma blockSpan_contra {m : ℕ} {F : (Fin m → ℕ) → ℤ} (hspan : BlockSpan m F)
    (h0 : ∀ w, FibFinWord w → blockIso m F w = 0) : False :=
  not_isUnit_zero (hspan 0 fun w hw => by rw [h0 w hw])

/-- The self-loop at `0^m`. -/
lemma blockZero_edge {m : ℕ} : BlockEdge (blockZero m).1 (blockZero m).1 := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  unfold blockLast blockZero; split_ifs <;> simp

lemma blockVar_nonneg {m : ℕ} (F : (Fin m → ℕ) → ℤ) : 0 ≤ blockVar m F :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (blockPi_pos i).le (blockM_nonneg i j)) (sq_nonneg _)

/-- Under the span condition `v > 0`. -/
lemma blockVar_pos {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (hspan : BlockSpan m F) :
    0 < blockVar m F := by
  rcases (blockVar_nonneg F).lt_or_eq with h | h
  · exact h
  exfalso
  have hd := blockPoissonData hm F
  have hz := ((blockGraph m hm).variance_eq_zero_iff (blockGraph_primitive hm) hd).1 h.symm
  have hedge : ∀ u u' : BlockState m, BlockEdge u.1 u'.1 →
      (F u.1 : ℝ) - blockMu m F = blockPoisson m F u - blockPoisson m F u' :=
    fun u u' he => hz ⟨(u, u'), he⟩
  have hβ : (blockBeta m F : ℝ) = blockMu m F := by
    have := hedge _ _ blockZero_edge
    rw [sub_self] at this
    have e : blockBeta m F = F (blockZero m).1 := rfl
    rw [e]; linarith
  refine blockSpan_contra hspan fun w hw => blockIso_eq_zero_of hm F (blockPoisson m F)
    (fun u u' he => ?_) w hw
  rw [hβ]; exact hedge u u' he

/-- For nonnegative scores under the span condition `μ > 0`. -/
lemma blockMu_pos {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (hspan : BlockSpan m F)
    (hF : ∀ u : BlockState m, 0 ≤ F u.1) : 0 < blockMu m F := by
  have hnn : ∀ u, 0 ≤ blockPi m u * (F u.1 : ℝ) :=
    fun u => mul_nonneg (blockPi_pos u).le (by exact_mod_cast hF u)
  rcases (sum_nonneg fun u (_ : u ∈ univ) => hnn u).lt_or_eq with h | h
  · exact h
  exfalso
  have hall := (sum_eq_zero_iff_of_nonneg fun u _ => hnn u).1 h.symm
  have hF0 : ∀ u : BlockState m, (F u.1 : ℝ) = 0 := fun u => by
    have := hall u (mem_univ _)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (blockPi_pos u).ne'
    · exact h1
  have hβ : (blockBeta m F : ℝ) = 0 := hF0 (blockZero m)
  refine blockSpan_contra hspan fun w hw => blockIso_eq_zero_of hm F (fun _ => 0)
    (fun u u' _ => ?_) w hw
  rw [hF0 u, hβ]

/-- Paper: cllt:block-markov and the definitions before cllt:blockresult. -/
theorem blockMarkov_holds : BlockMarkovStatement := by
  intro m hm F
  refine ⟨blockM_row hm, blockM_pow_pos hm, blockPi_pos, blockPi_sum hm, blockPi_stat hm,
    fun p hp0 hp1 hpP => blockPi_unique hm p hp0 hp1 hpP,
    ⟨blockPoisson m F, blockPoisson_spec hm F, fun h hh => blockPoisson_unique hm F h _ hh
      (blockPoisson_spec hm F)⟩,
    ⟨blockGraph m hm, blockGraph_is hm, blockGraph_mat hm, blockGraph_primitive hm,
      blockPoissonData hm F⟩,
    blockMart hm F, blockVar_formula hm F, blockVar_pos hm F, blockMu_pos hm F⟩

end GelfondSarnak.LocalLaws
