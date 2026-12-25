import GelfondSarnak.Morphic.OrdResonance

/-!
# Ordered lists as sequences of pieces

Paper, Appendix E, Lemma `d:ordered-lists`: the increasing and decreasing ordered lists
`U_b(v) ⋯ U_{b+K-1}(v)` and `U_{b+K-1}(v) ⋯ U_b(v)` are written uniformly as
`ordList dec v b K`, whose `k`-th piece is `U_{i_k}(v)` with `i_k = ordIdx dec b K k`.
This file collects the decomposition of the phase sum into pieces, the admissibility of
the pieces, the polynomial growth bounds of the piece lengths
(`l_i = c i^d + o(i^d)`, uniformly relative to the largest index), and the counting
estimate of the case `L = ∞` ("The lower indices total `O(ξ^{d+1}b^{d+1}+1)`; if present,
`K ≥ b/2`, so their relative cost is `O(ξ^{d+1})+o(1)`").
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- The index of the `k`-th piece: `b + k` (increasing) or `b + (K - 1 - k)` (decreasing). -/
def ordIdx (dec : Bool) (b K k : ℕ) : ℕ := if dec then b + (K - 1 - k) else b + k

theorem sum_ordIdx {M : Type*} [AddCommMonoid M] (f : ℕ → M) (dec : Bool) (b K : ℕ) :
    ∑ k ∈ range K, f (ordIdx dec b K k) = ∑ i ∈ range K, f (b + i) := by
  cases dec
  · simp [ordIdx]
  · simp only [ordIdx, ↓reduceIte]
    exact Finset.sum_range_reflect (fun i => f (b + i)) K

theorem ordIdx_mem {dec : Bool} {b K k : ℕ} (hk : k < K) :
    b ≤ ordIdx dec b K k ∧ ordIdx dec b K k + 1 ≤ b + K := by
  cases dec <;> simp only [ordIdx] <;> constructor <;> simp <;> omega

theorem ordIdx_injOn (dec : Bool) (b K : ℕ) :
    Set.InjOn (ordIdx dec b K) (range K : Set ℕ) := by
  intro k hk k' hk' h
  simp only [coe_range, Set.mem_Iio] at hk hk'
  cases dec <;> simp only [ordIdx] at h <;> simp at h <;> omega

theorem ordIdx_succ (dec : Bool) {b K k : ℕ} (hk : k + 1 < K) :
    ordIdx dec b K (k + 1) = ordIdx dec b K k + 1 ∨
      ordIdx dec b K k = ordIdx dec b K (k + 1) + 1 := by
  cases dec <;> simp only [ordIdx] <;> simp <;> omega

/-- The real distance between the normalized index and the linear profile. -/
theorem abs_ordIdx_sub_le (dec : Bool) {b K k : ℕ} (hK : 1 ≤ K) (he1 : 1 ≤ b + K - 1) (hk : k < K)
    (α : ℝ) :
    |(ordIdx dec b K k : ℝ) / (b + K - 1 : ℕ) -
        (if dec then 1 - (1 - α) * ((k : ℝ) / K) else α + (1 - α) * ((k : ℝ) / K))| ≤
      2 * |(b : ℝ) / (b + K - 1 : ℕ) - α| + 1 / (b + K - 1 : ℕ) := by
  set e : ℕ := b + K - 1 with he
  have hbe : b + K = e + 1 := by omega
  have he0 : 0 < e := by omega
  have he1 : (0 : ℝ) < e := by exact_mod_cast he0
  have hKr : (K : ℝ) = e + 1 - b := by
    have : ((b + K : ℕ) : ℝ) = ((e + 1 : ℕ) : ℝ) := by rw [hbe]
    push_cast at this; linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKe : (K : ℝ) / e - (1 - α) = -((b : ℝ) / e - α) + 1 / e := by
    rw [hKr]; field_simp; ring
  have hkK : 0 ≤ (k : ℝ) / K ∧ (k : ℝ) / K ≤ 1 := by
    refine ⟨by positivity, (div_le_one hK0).mpr (by exact_mod_cast hk.le)⟩
  have h1 : |(K : ℝ) / e - (1 - α)| ≤ |(b : ℝ) / e - α| + 1 / e := by
    rw [hKe]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / e)]
  cases dec
  · simp only [ordIdx, Bool.false_eq_true, ↓reduceIte]
    have : ((b + k : ℕ) : ℝ) / e - (α + (1 - α) * ((k : ℝ) / K)) =
        ((b : ℝ) / e - α) + (k : ℝ) / K * ((K : ℝ) / e - (1 - α)) := by
      push_cast; field_simp; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hkK.1]
    have h2 : (k : ℝ) / K * |(K : ℝ) / e - (1 - α)| ≤ |(K : ℝ) / e - (1 - α)| :=
      mul_le_of_le_one_left (abs_nonneg _) hkK.2
    have h3 : (0 : ℝ) ≤ |(b : ℝ) / e - α| := abs_nonneg _
    linarith
  · simp only [ordIdx, ↓reduceIte]
    have hbk : b + (K - 1 - k) = e - k := by omega
    rw [hbk]
    have : ((e - k : ℕ) : ℝ) / e - (1 - (1 - α) * ((k : ℝ) / K)) =
        -((k : ℝ) / K * ((K : ℝ) / e - (1 - α))) := by
      rw [Nat.cast_sub (by omega)]; field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hkK.1]
    have h2 : (k : ℝ) / K * |(K : ℝ) / e - (1 - α)| ≤ |(K : ℝ) / e - (1 - α)| :=
      mul_le_of_le_one_left (abs_nonneg _) hkK.2
    have h3 : (0 : ℝ) ≤ |(b : ℝ) / e - α| := abs_nonneg _
    linarith

/-- Partial sums of nonnegative terms up to and including `k` are at most the total. -/
theorem sum_range_add_le {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {k K : ℕ} (hk : k < K) :
    ∑ k' ∈ range k, x k' + x k ≤ ∑ k' ∈ range K, x k' := by
  rw [← sum_range_succ]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk) fun i _ _ => hx i

namespace MorphicPresentation

variable (Q : MorphicPresentation)

/-- The ordered list `U_{i_0}(v) ⋯ U_{i_{K-1}}(v)`. -/
def ordList (dec : Bool) (v : List Q.Letter) (b K : ℕ) : List ℂ :=
  (List.range K).flatMap fun k => Q.tileW (ordIdx dec b K k) v

theorem ordList_false (v : List Q.Letter) (b K : ℕ) : Q.ordList false v b K = Q.incList v b K := by
  simp [ordList, incList, ordIdx]

theorem reverse_range_eq (K : ℕ) : (List.range K).reverse = (List.range K).map (K - 1 - ·) := by
  conv_lhs => rw [List.range_eq_range', List.reverse_range']
  simp

theorem ordList_true (v : List Q.Letter) (b K : ℕ) : Q.ordList true v b K = Q.decList v b K := by
  rw [ordList, decList, reverse_range_eq, List.flatMap_map]
  rfl

variable {Q}

theorem mem_ordList_norm_le (hob : Q.OneBounded) (dec : Bool) (v : List Q.Letter) (b K : ℕ) :
    ∀ z ∈ Q.ordList dec v b K, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hz
  exact Q.mem_tileW_norm_le hob _ v z hk

/-- The total length. -/
theorem length_ordList (dec : Bool) (v : List Q.Letter) (b K : ℕ) :
    ((Q.ordList dec v b K).length : ℝ) = ∑ i ∈ range K, ((Q.tileW (b + i) v).length : ℝ) := by
  rw [ordList, length_flatMap_range]
  exact sum_ordIdx (fun i => ((Q.tileW i v).length : ℝ)) dec b K

/-- The start of the `k`-th piece. -/
def ordStart (dec : Bool) (v : List Q.Letter) (b K : ℕ) (A : ℝ) (k : ℕ) : ℝ :=
  A + ∑ k' ∈ range k, ((Q.tileW (ordIdx dec b K k') v).length : ℝ)

/-- The phase sum is the sum of the phase sums of the pieces at their starts. -/
theorem phaseSum_ordList (t A : ℝ) (dec : Bool) (v : List Q.Letter) (b K : ℕ) :
    phaseSum t A (Q.ordList dec v b K) =
      ∑ k ∈ range K, phaseSum t (Q.ordStart dec v b K A k) (Q.tileW (ordIdx dec b K k) v) :=
  phaseSum_flatMap t A _ K

/-- Admissible placements of the list give admissible placements of the pieces. -/
theorem ordStart_admissible {δ N A : ℝ} {dec : Bool} {v : List Q.Letter} {b K : ℕ}
    (h1 : δ * N ≤ A) (h2 : A + (Q.ordList dec v b K).length ≤ N + 1) {k : ℕ} (hk : k < K) :
    δ * N ≤ Q.ordStart dec v b K A k ∧
      Q.ordStart dec v b K A k + (Q.tileW (ordIdx dec b K k) v).length ≤ N + 1 := by
  have hx : ∀ k, (0 : ℝ) ≤ ((Q.tileW (ordIdx dec b K k) v).length : ℝ) := fun _ => by positivity
  have hs := sum_range_add_le hx hk
  rw [ordList, length_flatMap_range] at h2
  unfold ordStart
  constructor
  · have := Finset.sum_nonneg fun k' (_ : k' ∈ range k) => hx k'
    linarith
  · linarith

end MorphicPresentation

/-! ### Polynomial growth of the piece lengths -/

theorem growthLim_one_iff {l : ℕ → ℝ} {d : ℕ} {κ : ℝ} :
    GrowthLim l d 1 κ ↔ Tendsto (fun i : ℕ => l i / (i : ℝ) ^ d) atTop (𝓝 κ) := by
  unfold GrowthLim
  simp only [one_pow, mul_one]

/-- `l_i ≤ C + (κ + 1) e^d` for all `i ≤ e`. -/
theorem exists_growth_bound {l : ℕ → ℝ} {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (h : GrowthLim l d 1 κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i e : ℕ, i ≤ e → l i ≤ C + (κ + 1) * (e : ℝ) ^ d := by
  rw [growthLim_one_iff] at h
  obtain ⟨I, hI⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds (lt_add_one κ)))
  set C : ℝ := ∑ i ∈ range (I + 1), |l i| with hC
  refine ⟨C, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i e hie => ?_⟩
  have hpow : (i : ℝ) ^ d ≤ (e : ℝ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hie) d
  have hC0 : 0 ≤ (κ + 1) * (e : ℝ) ^ d := by positivity
  by_cases hiI : I + 1 ≤ i
  · have hi := hI i (by omega)
    have hi0 : (0 : ℝ) < (i : ℝ) ^ d := pow_pos (by exact_mod_cast (show 0 < i by omega)) d
    rw [div_lt_iff₀ hi0] at hi
    have hCn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  · have : |l i| ≤ C := Finset.single_le_sum (f := fun i => |l i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
    linarith [le_abs_self (l i)]

/-- Paper: "The eventual polynomial formula": `l_i / e^d = c (i/e)^d + o(1)` uniformly for
`i ≤ e`, as `e → ∞`. -/
theorem growthLim_uniform {l : ℕ → ℝ} {d : ℕ} {κ : ℝ} (hd : 1 ≤ d) (h : GrowthLim l d 1 κ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ e : ℕ in atTop, ∀ i : ℕ, i ≤ e →
      |l i / (e : ℝ) ^ d - κ * ((i : ℝ) / e) ^ d| ≤ ε := by
  intro ε hε
  rw [growthLim_one_iff] at h
  have h2 := h.eventually (Metric.closedBall_mem_nhds κ (half_pos hε))
  obtain ⟨I, hI⟩ := eventually_atTop.mp h2
  set C : ℝ := ∑ i ∈ range (I + 1), |l i - κ * (i : ℝ) ^ d| with hC
  have hpow : Tendsto (fun e : ℕ => (e : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (2 * C / ε + 1), eventually_ge_atTop 1] with e he he1
  intro i hie
  have hed : (0 : ℝ) < (e : ℝ) ^ d := pow_pos (by exact_mod_cast he1) d
  have hCe : C ≤ ε / 2 * (e : ℝ) ^ d := by
    rw [div_add_one (ne_of_gt hε), div_le_iff₀ hε] at he
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hkey : |l i - κ * (i : ℝ) ^ d| ≤ ε / 2 * (e : ℝ) ^ d := by
    by_cases hiI : I + 1 ≤ i
    · have hi := hI i (by omega)
      rw [Real.dist_eq] at hi
      have hi1 : 1 ≤ i := by omega
      have hi0 : (0 : ℝ) < (i : ℝ) ^ d := pow_pos (by exact_mod_cast hi1) d
      have hpow' : (i : ℝ) ^ d ≤ (e : ℝ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast hie) d
      have : l i - κ * (i : ℝ) ^ d = (i : ℝ) ^ d * (l i / (i : ℝ) ^ d - κ) := by
        field_simp
      rw [this, abs_mul, abs_of_pos hi0]
      calc (i : ℝ) ^ d * |l i / (i : ℝ) ^ d - κ| ≤ (e : ℝ) ^ d * (ε / 2) :=
            mul_le_mul hpow' hi (abs_nonneg _) hed.le
        _ = ε / 2 * (e : ℝ) ^ d := by ring
    · have : |l i - κ * (i : ℝ) ^ d| ≤ C :=
        Finset.single_le_sum (f := fun i => |l i - κ * (i : ℝ) ^ d|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      linarith
  have : l i / (e : ℝ) ^ d - κ * ((i : ℝ) / e) ^ d = (l i - κ * (i : ℝ) ^ d) / (e : ℝ) ^ d := by
    rw [div_pow]; field_simp
  rw [this, abs_div, abs_of_pos hed, div_le_iff₀ hed]
  nlinarith

end

end GelfondSarnak.Morphic
