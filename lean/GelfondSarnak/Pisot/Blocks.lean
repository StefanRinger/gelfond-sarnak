import GelfondSarnak.Pisot.OrbitRep

/-!
# Assembly on intervals (Appendix E, "On each resulting interval…")

The combinatorial part of the approximation `Z`: the inputs `n < N` are cut into `J` intervals
`[⌊iN/J⌋, ⌊(i+1)N/J⌋)`. On an interval without a change point of the upper data the approximant
is the trigonometric polynomial for the common upper data; intervals with a change point get the
zero polynomial (`blocks_assembly`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

theorem sum_blocks {c : ℕ → ℕ} (hc : Monotone c) (g : ℕ → ℝ) (J : ℕ) :
    ∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)), g n = ∑ n ∈ Ico (c 0) (c J), g n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, sum_Ico_consecutive _ (hc (Nat.zero_le _)) (hc (Nat.le_succ _))]

theorem block_len_le {N J : ℕ} (hJ : 0 < J) (i : ℕ) :
    (((i + 1) * N / J : ℕ) : ℝ) - ((i * N / J : ℕ) : ℝ) ≤ N / J + 1 := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [← Nat.floor_div_eq_div (K := ℝ), ← Nat.floor_div_eq_div (K := ℝ)]
  have h1 := Nat.floor_le (show (0 : ℝ) ≤ (((i + 1) * N : ℕ) : ℝ) / J by positivity)
  have h2 := Nat.lt_floor_add_one ((((i * N : ℕ) : ℝ)) / J)
  have e : (((i + 1) * N : ℕ) : ℝ) / J = ((i * N : ℕ) : ℝ) / J + N / J := by
    push_cast; field_simp
  linarith

open Classical in
theorem card_blocks_hit_le {c : ℕ → ℕ} (hc : Monotone c) (J : ℕ) (Ch : Finset ℕ) :
    ((range J).filter fun i => ∃ m ∈ Ch, c i ≤ m ∧ m + 1 < c (i + 1)).card ≤ Ch.card := by
  refine Finset.card_le_card_of_injOn
    (fun i => if h : ∃ m ∈ Ch, c i ≤ m ∧ m + 1 < c (i + 1) then h.choose else 0) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    simp only [dif_pos hi.2]
    exact hi.2.choose_spec.1
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    simp only [dif_pos hi.2, dif_pos hj.2] at hij
    have hi' := hi.2.choose_spec.2
    have hj' := hj.2.choose_spec.2
    rw [hij] at hi'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hc (show i + 1 ≤ j by omega)
      omega
    · have := hc (show j + 1 ≤ i by omega)
      omega

theorem chain_const {α : Type*} (f : ℕ → α) (P : ℕ → Prop) {lo hi : ℕ}
    (hstep : ∀ m, lo ≤ m → m + 1 < hi → P m → f (m + 1) = f m)
    (hP : ∀ m m', m ≤ m' → P m → P m') {n₁ : ℕ} (h₁ : lo ≤ n₁) (hP₁ : P n₁) :
    ∀ d, n₁ + d < hi → f (n₁ + d) = f n₁ := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [← add_assoc, hstep _ (by omega) (by omega) (hP _ _ (by omega) hP₁), ih (by omega)]

theorem trigPoly_zero {k : ℕ} (θ : Fin k → ℝ) (n : ℕ) : trigPoly (0 : Fin k → ℂ) θ n = 0 := by
  simp [trigPoly]

open Classical in
/-- Paper, Appendix E ("On each resulting interval…"): assembly of the approximant on the
intervals `[⌊iN/J⌋, ⌊(i+1)N/J⌋)` from approximants `Af x` for each value `x` of the upper data
`dat`, which changes only at the points of `Ch` (among the good inputs, an upper set). -/
theorem blocks_assembly {α : Type*} [Inhabited α] {k : ℕ} (θ : Fin k → ℝ) {B η : ℝ}
    (hB0 : 0 ≤ B) (hη : 0 ≤ η) (N J : ℕ) (hJ : 0 < J) (V : ℕ → ℂ) (hV : ∀ n, ‖V n‖ ≤ B)
    (dat : ℕ → α) (Af : α → Fin k → ℂ) (hAfB : ∀ x j, ‖Af x j‖ ≤ B)
    (hAfT : ∀ x n, ‖trigPoly (Af x) θ n‖ ≤ B) (Bad Ch : Finset ℕ) (Good : ℕ → Prop)
    (hGood : ∀ m m', m ≤ m' → Good m → Good m')
    (hstep : ∀ m < N, m ∉ Ch → Good m → dat (m + 1) = dat m)
    (happ : ∀ n < N, n ∉ Bad → Good n → ‖V n - trigPoly (Af (dat n)) θ n‖ ≤ η)
    {X : ℝ} (hX : (((range N).filter fun n => n ∈ Bad ∨ ¬ Good n).card : ℝ) ≤ X) :
    ∃ (c : ℕ → ℕ) (A : ℕ → Fin k → ℂ), Monotone c ∧ c 0 = 0 ∧ c J = N ∧
      (∀ i j, ‖A i j‖ ≤ B) ∧ (∀ i < J, ∀ n ∈ Ico (c i) (c (i + 1)), ‖trigPoly (A i) θ n‖ ≤ B) ∧
      ∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)), ‖V n - trigPoly (A i) θ n‖ ≤
        η * N + 2 * B * X + B * Ch.card * (N / J + 1) := by
  set c : ℕ → ℕ := fun i => i * N / J with hcdef
  have hc : Monotone c := fun i j hij => Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)
  have hc0 : c 0 = 0 := by simp [hcdef]
  have hcJ : c J = N := by simp only [hcdef]; rw [Nat.mul_comm, Nat.mul_div_cancel _ hJ]
  have hcN : ∀ i < J, c (i + 1) ≤ N := fun i hi => hcJ ▸ hc (by omega)
  set hit : ℕ → Prop := fun i => ∃ m ∈ Ch, c i ≤ m ∧ m + 1 < c (i + 1) with hhit
  set rep : ℕ → α := fun i =>
    if h : ∃ n ∈ Ico (c i) (c (i + 1)), Good n then dat h.choose else default with hrep
  set A : ℕ → Fin k → ℂ := fun i => if hit i then 0 else Af (rep i) with hA
  -- on a block without change point, the data are constant on the good inputs
  have hconst : ∀ i < J, ¬ hit i → ∀ n ∈ Ico (c i) (c (i + 1)), Good n → dat n = rep i := by
    intro i hi hni n hn hGn
    have hex : ∃ n ∈ Ico (c i) (c (i + 1)), Good n := ⟨n, hn, hGn⟩
    simp only [hrep, dif_pos hex]
    obtain ⟨hn₀, hG₀⟩ := hex.choose_spec
    set n₀ := hex.choose
    rw [Finset.mem_Ico] at hn hn₀
    have hstep' : ∀ m, c i ≤ m → m + 1 < c (i + 1) → Good m → dat (m + 1) = dat m := by
      intro m h1 h2 hGm
      refine hstep m (by have := hcN i hi; omega) (fun hm => hni ⟨m, hm, h1, h2⟩) hGm
    rcases le_total n₀ n with h | h
    · have := chain_const dat Good hstep' hGood hn₀.1 hG₀ (n - n₀) (by omega)
      rwa [Nat.add_sub_cancel' h] at this
    · have := chain_const dat Good hstep' hGood hn.1 hGn (n₀ - n) (by omega)
      rw [Nat.add_sub_cancel' h] at this
      exact this.symm
  refine ⟨c, A, hc, hc0, hcJ, fun i j => ?_, fun i _ n _ => ?_, ?_⟩
  · simp only [hA]
    split_ifs
    · simpa using hB0
    · exact hAfB _ _
  · simp only [hA]
    split_ifs
    · rw [trigPoly_zero]; simpa using hB0
    · exact hAfT _ _
  -- the pointwise bound
  set h : ℕ → ℝ := fun n => η + 2 * B * (if n ∈ Bad ∨ ¬ Good n then 1 else 0) with hh
  set q : ℕ → ℝ := fun i => if hit i then B else 0 with hq
  have hpt : ∀ i < J, ∀ n ∈ Ico (c i) (c (i + 1)), ‖V n - trigPoly (A i) θ n‖ ≤ h n + q i := by
    intro i hi n hn
    have hnN : n < N := by rw [Finset.mem_Ico] at hn; have := hcN i hi; omega
    by_cases hhi : hit i
    · simp only [hA, hq, hh, if_pos hhi, trigPoly_zero, sub_zero]
      have : 0 ≤ 2 * B * (if n ∈ Bad ∨ ¬ Good n then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith [hV n]
    · simp only [hA, hq, if_neg hhi, add_zero]
      by_cases hb : n ∈ Bad ∨ ¬ Good n
      · simp only [hh, if_pos hb, mul_one]
        have := norm_sub_le (V n) (trigPoly (Af (rep i)) θ n)
        linarith [hV n, hAfT (rep i) n]
      · simp only [hh, if_neg hb, mul_zero, add_zero]
        push Not at hb
        rw [← hconst i hi hhi n hn hb.2]
        exact happ n hnN hb.1 hb.2
  calc ∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)), ‖V n - trigPoly (A i) θ n‖
      ≤ ∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)), (h n + q i) :=
        sum_le_sum fun i hi => sum_le_sum fun n hn => hpt i (mem_range.1 hi) n hn
    _ = ∑ i ∈ range J, ∑ n ∈ Ico (c i) (c (i + 1)), h n +
          ∑ i ∈ range J, ((c (i + 1) - c i : ℕ) : ℝ) * q i := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (η * N + 2 * B * X) + B * Ch.card * (N / J + 1) := by
        gcongr
        · rw [sum_blocks hc, hc0, hcJ, ← range_eq_Ico, sum_add_distrib, sum_const, card_range,
            nsmul_eq_mul, ← mul_sum, sum_boole]
          have h2B : 0 ≤ 2 * B := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hX h2B]
        · calc ∑ i ∈ range J, ((c (i + 1) - c i : ℕ) : ℝ) * q i
              ≤ ∑ i ∈ (range J).filter hit, B * (N / J + 1) := by
                rw [sum_filter]
                refine sum_le_sum fun i _ => ?_
                simp only [hq]
                split_ifs with hhi
                · rw [Nat.cast_sub (hc (Nat.le_succ i)), mul_comm]
                  exact mul_le_mul_of_nonneg_left (block_len_le hJ i) hB0
                · simp
            _ = ((range J).filter hit).card * (B * (N / J + 1)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ Ch.card * (B * (N / J + 1)) := by
                have hcard : (((range J).filter hit).card : ℝ) ≤ Ch.card := by
                  exact_mod_cast card_blocks_hit_le hc J Ch
                exact mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = B * Ch.card * (N / J + 1) := by ring

end

end GelfondSarnak.Pisot
