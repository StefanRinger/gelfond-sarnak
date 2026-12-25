import GelfondSarnak.LocalLaws.BlockCubeDefect
import GelfondSarnak.PisotNumeration.COstKMeas

/-!
# Block cube: score changes of local digit changes

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`: "No changed length-`m` block
can meet a newly inserted nonzero digit", "No term straddling two blocks changes, so the averaged
phase product is the product of the separate averages times fixed exterior factors". The score
`F_∘` of a digit sequence is a sum over length-`m` windows; a change confined to `[lo, hi)`
changes only the windows meeting `[lo, hi)`.

* `bcScoreD`, `bcHD`: the score and `H_j` as functions of the circle digit sequence;
* `bc_score_multi`: changes on `m`-separated windows add up;
* `bc_score_pair`: the score change depends only on the digits near the window;
* `bc_score_iso`: on padded patterns the score change is the isolated score difference.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-- The score `F_∘` of a (Fib-indexed) digit sequence: the sum of `F` over the windows starting
at `i ∈ [2, W - m]`. -/
def bcScoreD (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (δ : ℕ → ℕ) : ℤ :=
  ∑ i ∈ Icc 2 (W - m), F (fun t : Fin m => δ (i + t))

/-- `H_j` as a function of the digit sequence: `e(θ F_∘) b(first m letters, last m letters)`. -/
def bcHD (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ) (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ)
    (δ : ℕ → ℕ) : ℂ :=
  eR (θ * (bcScoreD m F W δ : ℝ)) * b (fun t => δ (2 + t)) (fun t => δ (W - m + t))

lemma bc_blockCubeH_eq (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (x : ℝ) :
    blockCubeH m F W θ b x = bcHD m F W θ b (fun i => fibCircDigit i x) := rfl

/-! ### Window terms -/

lemma bc_win_eq {m : ℕ} (F : (Fin m → ℕ) → ℤ) {δ δ' : ℕ → ℕ} {i : ℕ}
    (h : ∀ t : Fin m, δ (i + t) = δ' (i + t)) :
    F (fun t : Fin m => δ (i + t)) = F (fun t : Fin m => δ' (i + t)) := by
  congr 1; funext t; exact h t

/-- Paper: cllt:blockcube. Changes on `m`-separated windows add up. -/
theorem bc_score_multi {m : ℕ} (F : (Fin m → ℕ) → ℤ) (W : ℕ) {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (lo hi : ι → ℕ) (δ δs : ℕ → ℕ) (δk : ι → ℕ → ℕ)
    (hδk : ∀ k ∈ T, ∀ j, ¬ (lo k ≤ j ∧ j < hi k) → δk k j = δ j)
    (hin : ∀ k ∈ T, ∀ j, lo k ≤ j → j < hi k → δs j = δk k j)
    (hout : ∀ j, (∀ k ∈ T, ¬ (lo k ≤ j ∧ j < hi k)) → δs j = δ j)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → ∀ j j', lo k ≤ j → j < hi k → lo k' ≤ j' →
      j' < hi k' → j + m ≤ j' ∨ j' + m ≤ j) :
    bcScoreD m F W δs - bcScoreD m F W δ =
      ∑ k ∈ T, (bcScoreD m F W (δk k) - bcScoreD m F W δ) := by
  classical
  unfold bcScoreD
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hP : ∃ k₀ ∈ T, ∃ t : Fin m, lo k₀ ≤ i + t ∧ i + t < hi k₀
  · obtain ⟨k₀, hk₀, t₀, ht₀⟩ := hP
    have hother : ∀ k ∈ T, k ≠ k₀ → ∀ t : Fin m, ¬ (lo k ≤ i + t ∧ i + t < hi k) := by
      intro k hk hne t ht
      rcases hsep k hk k₀ hk₀ hne (i + t) (i + t₀) ht.1 ht.2 ht₀.1 ht₀.2 with h | h <;>
        · have := t.isLt; have := t₀.isLt; omega
    rw [sum_eq_single_of_mem k₀ hk₀ fun k hk hne => by
      rw [bc_win_eq F (δ := δk k) (δ' := δ) fun t => hδk k hk _ (hother k hk hne t), sub_self]]
    congr 1
    refine bc_win_eq F fun t => ?_
    by_cases ht : lo k₀ ≤ i + t ∧ i + t < hi k₀
    · exact hin k₀ hk₀ _ ht.1 ht.2
    · rw [hout _ fun k hk => if h : k = k₀ then h ▸ ht else hother k hk h t, hδk k₀ hk₀ _ ht]
  · push_neg at hP
    have h1 : F (fun t : Fin m => δs (i + t)) = F (fun t : Fin m => δ (i + t)) :=
      bc_win_eq F fun t => hout _ fun k hk h => by
        have := hP k hk t h.1; omega
    rw [h1, sub_self]
    refine (sum_eq_zero fun k hk => ?_).symm
    rw [bc_win_eq F (δ := δk k) (δ' := δ) fun t => hδk k hk _ fun h => by
      have := hP k hk t h.1; omega, sub_self]

/-- The end letters are unchanged by changes away from the ends. -/
lemma bc_ends_eq {m W : ℕ} {δ δ' : ℕ → ℕ} {lo hi : ℕ} (hlo : 2 + m ≤ lo) (hhi : hi + m ≤ W)
    (h : ∀ j, ¬ (lo ≤ j ∧ j < hi) → δ' j = δ j) :
    (fun t : Fin m => δ' (2 + t)) = (fun t : Fin m => δ (2 + t)) ∧
      (fun t : Fin m => δ' (W - m + t)) = (fun t : Fin m => δ (W - m + t)) := by
  constructor <;> funext t <;> exact h _ (by have := t.isLt; omega)

/-- Paper: cllt:blockcube. The score change of a change confined to `[lo, hi)` depends only on
the digits on `[lo - m, hi + m)`. -/
theorem bc_score_pair {m : ℕ} (F : (Fin m → ℕ) → ℤ) (W : ℕ) {δ₁ δ₁' δ₂ δ₂' : ℕ → ℕ}
    {lo hi : ℕ} (h1 : ∀ j, ¬ (lo ≤ j ∧ j < hi) → δ₁' j = δ₁ j)
    (h2 : ∀ j, ¬ (lo ≤ j ∧ j < hi) → δ₂' j = δ₂ j)
    (hag : ∀ j, lo ≤ j + m → j < hi + m → δ₁ j = δ₂ j)
    (hag' : ∀ j, lo ≤ j → j < hi → δ₁' j = δ₂' j) :
    bcScoreD m F W δ₁' - bcScoreD m F W δ₁ = bcScoreD m F W δ₂' - bcScoreD m F W δ₂ := by
  unfold bcScoreD
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hP : ∃ t : Fin m, lo ≤ i + t ∧ i + t < hi
  · obtain ⟨t₀, ht₀⟩ := hP
    have hr : ∀ t : Fin m, lo ≤ i + t + m ∧ i + t < hi + m := fun t => by
      have := t.isLt; have := t₀.isLt; omega
    rw [bc_win_eq F (δ := δ₁) (δ' := δ₂) fun t => hag _ (hr t).1 (hr t).2,
      bc_win_eq F (δ := δ₁') (δ' := δ₂') fun t => ?_]
    by_cases ht : lo ≤ i + t ∧ i + t < hi
    · exact hag' _ ht.1 ht.2
    · rw [h1 _ ht, h2 _ ht, hag _ (hr t).1 (hr t).2]
  · push_neg at hP
    rw [bc_win_eq F (δ := δ₁') (δ' := δ₁) fun t => h1 _ fun h => by have := hP t h.1; omega,
      bc_win_eq F (δ := δ₂') (δ' := δ₂) fun t => h2 _ fun h => by have := hP t h.1; omega,
      sub_self, sub_self]

/-! ### Isolated scores of padded patterns -/

lemma bc_iso_sum {m : ℕ} (F : (Fin m → ℕ) → ℤ) {e : ℤ → ℕ} {E : ℕ}
    (he : ∀ t, e t ≠ 0 → -(E : ℤ) ≤ t ∧ t < E) :
    blockIso m F e = ∑ t ∈ Ico (-(E : ℤ) - m) (E : ℤ),
      (F (fun s : Fin m => e (t + s)) - blockBeta m F) := by
  unfold blockIso
  refine finsum_eq_finsetSum_of_support_subset _ fun t ht => ?_
  simp only [Function.mem_support, ne_eq] at ht
  simp only [coe_Ico, Set.mem_Ico]
  by_contra hc
  apply ht
  have : (fun s : Fin m => e (t + s)) = fun _ => 0 := by
    funext s
    by_contra hs
    have := he _ hs
    have := s.isLt
    omega
  rw [this]; unfold blockBeta; simp

/-- Paper: cllt:blockcube. On padded patterns at the place `k`, the score change is the
difference of isolated scores. -/
theorem bc_score_iso {m : ℕ} (F : (Fin m → ℕ) → ℤ) (W : ℕ) {e e' : ℤ → ℕ} {E k : ℕ}
    (he : ∀ t, e t ≠ 0 → -(E : ℤ) ≤ t ∧ t < E) (he' : ∀ t, e' t ≠ 0 → -(E : ℤ) ≤ t ∧ t < E)
    {δ δ' : ℕ → ℕ} (hk : E + m + 2 ≤ k) (hW : k + E + m ≤ W)
    (hδ : ∀ i, k ≤ i + E + m → i < k + E + m → δ i = e ((i : ℤ) - k))
    (hδ' : ∀ i, k ≤ i + E + m → i < k + E + m → δ' i = e' ((i : ℤ) - k))
    (hout : ∀ i, ¬ (k ≤ i + E ∧ i < k + E) → δ' i = δ i) :
    bcScoreD m F W δ' - bcScoreD m F W δ = blockIso m F e' - blockIso m F e := by
  rw [bc_iso_sum F he, bc_iso_sum F he', ← sum_sub_distrib]
  unfold bcScoreD
  rw [← sum_sub_distrib]
  -- restrict the circle sum to the windows meeting `[k - E, k + E)`
  have hsub : Ico (k - E - m) (k + E) ⊆ Icc 2 (W - m) := fun i hi => by
    simp only [mem_Ico, mem_Icc] at hi ⊢; omega
  rw [← sum_subset hsub fun i hi hni => by
    have hP : ∀ t : Fin m, ¬ (k ≤ i + t + E ∧ i + t < k + E) := fun t ht => by
      simp only [mem_Ico, not_and_or, not_le, not_lt] at hni
      have := t.isLt; omega
    rw [bc_win_eq F (δ := δ') (δ' := δ) fun t => hout _ (hP t), sub_self]]
  -- reindex `i = k + t`
  rw [show Ico (-(E : ℤ) - m) (E : ℤ) = (Ico (k - E - m) (k + E)).image
      (fun i : ℕ => (i : ℤ) - k) by
    ext t
    simp only [mem_Ico, mem_image]
    constructor
    · intro ht; exact ⟨(t + k).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega]
  rw [sum_image fun i _ j _ h => by simpa using h]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_Ico] at hi
  have hr : ∀ t : Fin m, k ≤ i + t + E + m ∧ i + t < k + E + m := fun t => by
    have := t.isLt; omega
  rw [bc_win_eq F (δ := δ') (δ' := fun j => e' ((j : ℤ) - k)) fun t => hδ' _ (hr t).1 (hr t).2,
    bc_win_eq F (δ := δ) (δ' := fun j => e ((j : ℤ) - k)) fun t => hδ _ (hr t).1 (hr t).2]
  have e1 : ∀ t : Fin m, (((i + t : ℕ) : ℤ) - k) = (i : ℤ) - k + t := fun t => by
    push_cast; ring
  simp only [e1]
  ring

end GelfondSarnak.LocalLaws
