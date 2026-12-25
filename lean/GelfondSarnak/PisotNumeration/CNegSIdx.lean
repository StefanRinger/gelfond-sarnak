import GelfondSarnak.PisotNumeration.CNegSGrid

/-!
# Case (B) sampling: the number of changes of the frozen index

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), the deep terminal reading:
the frozen index `⌊v q_{−J_- W}(1)⌋` of the deep reading must be constant on the translates of a
retained atom. Along a monotone sequence of arguments `x(n)` each coordinate `⌊x(n) u_m⌋` is
monotone (or antitone), so the number of `n < L` at which some translate `n + j`, `j ≤ w`,
changes the index is at most `w ∑_m (|u_m| (x(L+w) − x(0)) + 1)` (`cnegS_card_idx_change`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- For a monotone integer sequence, `#{n < L : g(n) < g(n+w)} ≤ w (g(L+w) − g(0))`. -/
theorem cnegS_card_mono_change (g : ℕ → ℤ) (hg : Monotone g) (w L : ℕ) :
    (((range L).filter (fun n => g n ≠ g (n + w))).card : ℤ) ≤ w * (g (L + w) - g 0) := by
  classical
  have h1 : (((range L).filter (fun n => g n ≠ g (n + w))).card : ℤ) ≤
      ∑ n ∈ range L, (g (n + w) - g n) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    have := hg (Nat.le_add_right n w)
    split_ifs with h
    · push_cast; omega
    · push_cast; omega
  have h2 : ∑ n ∈ range L, (g (n + w) - g n) = ∑ i ∈ range w, (g (L + i) - g i) := by
    have e : ∀ n, g (n + w) - g n = ∑ i ∈ range w, (g (n + i + 1) - g (n + i)) := fun n => by
      have := Finset.sum_range_sub (fun i => g (n + i)) w
      simp only [add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_assoc]
    rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Finset.sum_range_sub (fun n => g (n + i)) L
    simp only [zero_add] at this
    rw [← this]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show n + 1 + i = n + i + 1 by ring]
  have h3 : ∑ i ∈ range w, (g (L + i) - g i) ≤ ∑ _i ∈ range w, (g (L + w) - g 0) :=
    Finset.sum_le_sum fun i hi => by
      rw [Finset.mem_range] at hi
      have a := hg (show L + i ≤ L + w by omega)
      have b := hg (Nat.zero_le i)
      omega
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  linarith

/-- Paper: c:arithmetic-sampling, case (B): the number of changes of the frozen index along a
monotone sequence of arguments. -/
theorem cnegS_card_idx_change {d : ℕ} (x : ℕ → ℝ) (hmono : Monotone x) (u : Fin d → ℝ)
    (w L : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < L ∧ ∃ j ≤ w,
      (fun m => ⌊x (n + j) * u m⌋) ≠ (fun m => ⌊x n * u m⌋)) :
    (s.card : ℝ) ≤ (w : ℝ) * ∑ m, (|u m| * (x (L + w) - x 0) + 1) := by
  classical
  set h : Fin d → ℕ → ℤ := fun m n => if 0 ≤ u m then ⌊x n * u m⌋ else -⌊x n * u m⌋ with hh
  have hmon : ∀ m, Monotone (h m) := by
    intro m n n' hnn'
    have hx := hmono hnn'
    simp only [hh]
    split_ifs with hu
    · exact Int.floor_le_floor (mul_le_mul_of_nonneg_right hx hu)
    · push Not at hu
      exact neg_le_neg (Int.floor_le_floor (mul_le_mul_of_nonpos_right hx hu.le))
  have hsub : s ⊆ Finset.univ.biUnion
      (fun m => (range L).filter (fun n => h m n ≠ h m (n + w))) := by
    intro n hn
    obtain ⟨hnL, j, hj, hne⟩ := hs n hn
    obtain ⟨m, hm⟩ : ∃ m, ⌊x (n + j) * u m⌋ ≠ ⌊x n * u m⌋ := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnL, ?_⟩⟩
    have a := hmon m (Nat.le_add_right n j)
    have b := hmon m (show n + j ≤ n + w by omega)
    have hne' : h m n ≠ h m (n + j) := by
      simp only [hh]
      split_ifs <;> omega
    omega
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hm : ∀ m : Fin d, ((((range L).filter (fun n => h m n ≠ h m (n + w))).card : ℕ) : ℝ) ≤
      (w : ℝ) * (|u m| * (x (L + w) - x 0) + 1) := by
    intro m
    have h1 := cnegS_card_mono_change (h m) (hmon m) w L
    have h2 : ((h m (L + w) - h m 0 : ℤ) : ℝ) ≤ |u m| * (x (L + w) - x 0) + 1 := by
      have hx := hmono (Nat.zero_le (L + w))
      simp only [hh]
      split_ifs with hu
      · have a := Int.floor_le (x (L + w) * u m)
        have b := Int.lt_floor_add_one (x 0 * u m)
        rw [abs_of_nonneg hu]
        push_cast
        nlinarith
      · push Not at hu
        have a := Int.lt_floor_add_one (x (L + w) * u m)
        have b := Int.floor_le (x 0 * u m)
        rw [abs_of_neg hu]
        push_cast
        nlinarith
    have h1' : ((((range L).filter (fun n => h m n ≠ h m (n + w))).card : ℕ) : ℝ) ≤
        (w : ℝ) * ((h m (L + w) - h m 0 : ℤ) : ℝ) := by exact_mod_cast h1
    exact h1'.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  calc (s.card : ℝ) ≤ ((∑ m, ((range L).filter (fun n => h m n ≠ h m (n + w))).card : ℕ) : ℝ) :=
        by exact_mod_cast hcard
    _ = ∑ m, ((((range L).filter (fun n => h m n ≠ h m (n + w))).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ m, (w : ℝ) * (|u m| * (x (L + w) - x 0) + 1) := Finset.sum_le_sum fun m _ => hm m
    _ = (w : ℝ) * ∑ m, (|u m| * (x (L + w) - x 0) + 1) := by rw [Finset.mul_sum]

end GelfondSarnak.PisotNumeration
