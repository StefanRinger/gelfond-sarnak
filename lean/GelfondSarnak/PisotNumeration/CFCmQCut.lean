import GelfondSarnak.PisotNumeration.CCharDyadic
import GelfondSarnak.Arithmetic.ProgressionTransfer

/-!
# From dyadic intervals to progression cuts in `[1, X]`

Paper, proof of Lemma `ccost:pair-transfer`: "Summing dyadic intervals geometrically gives the
corresponding uniform assertion on all intervals of `[1, X]`", and the proof of
`c:finite-state-comparison`: "progression Fourier coefficients again have absolute mass one".

`cfcmq_cut_bound`: if `|f| ≤ C'` and every dyadic block `[Y₀2^i, Y₀2^{i+1}) ∩ [l, u]` with
`Y₀2^i ≤ X` has all linearly twisted sums `|∑ f(n) e(θn)| ≤ η Y₀ 2^i`, then every progression
cut in `[1, X]` has `|∑ f| ≤ C'(Y₀ + 1) + 2ηX` (the initial range `n < Y₀` is trivial).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Arithmetic GelfondSarnak.Targets Finset

/-- Paper, `ccost:pair-transfer` (the dyadic summation and the progressions): blockwise bounds
uniform in linear twists give the bound on every progression cut of `[1, X]`. -/
theorem cfcmq_cut_bound {X Y0 η C' : ℝ} (hY0 : 0 < Y0) (hY0X : Y0 ≤ X) (hη : 0 ≤ η)
    (hC' : 0 ≤ C') (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ C') (cut : ProgressionCut)
    (hl : 1 ≤ cut.lower) (hu : cut.upper ≤ X)
    (hblock : ∀ i : ℕ, Y0 * 2 ^ i ≤ X → ∀ θ' : ℝ,
      ‖∑ n ∈ (ccharBlock Y0 ⌈cut.lower⌉₊ ⌊cut.upper⌋₊ i).indices, f n * e (θ' * (n : ℝ))‖ ≤
        η * (Y0 * 2 ^ i)) :
    ‖∑ n ∈ cut.indices ⌊X⌋₊, f n‖ ≤ C' * (Y0 + 1) + 2 * η * X := by
  classical
  set d := cut.modulus with hd
  have : NeZero d := ⟨by have := cut.modulus_pos; omega⟩
  set a : ZMod d := (cut.residue : ZMod d) with ha
  set l := ⌈cut.lower⌉₊ with hl'
  set u := ⌊cut.upper⌋₊ with hu'
  set G : ℕ → ℂ := fun n => if (n : ZMod d) = a then f n else 0 with hG
  have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, f n = ∑ n ∈ Icc l u, G n := by
    rw [cchar_cut_indices cut hl hu, sum_filter]
  have hIcc : ∀ n ∈ Icc l u, (n : ℝ) ≤ X := by
    intro n hn
    have h2 := (mem_Icc.mp hn).2
    have hu0 : 0 ≤ cut.upper := by
      by_contra hneg; push Not at hneg
      have h0 : u = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have h1 := (mem_Icc.mp hn).1
      have : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (by
        rw [hl']; exact (Nat.ceil_pos.mpr (by linarith)).ne')
      omega
    exact ((Nat.le_floor_iff hu0).mp h2).trans hu
  have hGb : ∀ n, ‖G n‖ ≤ C' := by
    intro n; rw [hG]; dsimp only
    split_ifs
    · exact hf n
    · simpa using hC'
  rw [hsum, ← sum_filter_add_sum_filter_not (Icc l u) (fun n : ℕ => (n : ℝ) < Y0)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the initial range
    refine (norm_sum_le _ _).trans ?_
    have hsub : (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0) ⊆ range (⌊Y0⌋₊ + 1) := by
      intro n hn
      rw [mem_range]
      have := Nat.le_floor (mem_filter.1 hn).2.le
      omega
    have hcard : (((Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0)).card : ℝ) ≤ Y0 + 1 := by
      have h1 := card_le_card hsub
      rw [card_range] at h1
      have h2 : ((⌊Y0⌋₊ + 1 : ℕ) : ℝ) ≤ Y0 + 1 := by
        push_cast; linarith [Nat.floor_le hY0.le]
      exact (by exact_mod_cast h1 : (_ : ℝ) ≤ ((⌊Y0⌋₊ + 1 : ℕ) : ℝ)).trans h2
    calc ∑ n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), ‖G n‖
        ≤ ∑ _n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), C' :=
          sum_le_sum fun n _ => hGb n
      _ = (((Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0)).card : ℝ) * C' := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Y0 + 1) * C' := mul_le_mul_of_nonneg_right hcard hC'
      _ = C' * (Y0 + 1) := mul_comm _ _
  · -- the blocks
    set Nb := Nat.log 2 ⌊X / Y0⌋₊ + 1 with hNb
    have hmaps : ∀ n ∈ (Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0),
        Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ ∈ range Nb := by
      intro n hn
      rw [mem_range, hNb, Nat.lt_succ_iff]
      refine Nat.log_mono_right (Nat.floor_le_floor ?_)
      exact div_le_div_of_nonneg_right (hIcc n (mem_filter.mp hn).1) hY0.le
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hblock' : ∀ i ∈ range Nb,
        ‖∑ n ∈ ((Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
            (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), G n‖ ≤ η * (Y0 * 2 ^ i) := by
      intro i hi
      rw [cchar_block_fiber hY0]
      have hZX : Y0 * 2 ^ i ≤ X := cchar_block_le hY0 hY0X (by rw [mem_range] at hi; omega)
      have heq : ∑ n ∈ (ccharBlock Y0 l u i).indices, G n =
          ∑ n ∈ (ccharBlock Y0 l u i).indices.filter (fun n : ℕ => (n : ZMod d) = a), f n := by
        rw [hG, sum_filter]
      rw [heq]
      exact progression_sum_bound _ f _ (by positivity) (hblock i hZX) d a
    refine (norm_sum_le _ _).trans ((sum_le_sum hblock').trans ?_)
    have hgeom := cchar_block_geom hY0 hY0X
    rw [← mul_sum]
    calc η * ∑ i ∈ range Nb, Y0 * 2 ^ i ≤ η * (2 * X) := mul_le_mul_of_nonneg_left hgeom hη
      _ = 2 * η * X := by ring

end GelfondSarnak.PisotNumeration
