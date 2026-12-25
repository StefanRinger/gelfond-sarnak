import GelfondSarnak.PisotNumeration.CFPrUClass
import GelfondSarnak.PisotNumeration.CFOrbInterval

/-!
# One high block of the prime evaluation

Paper, Theorem `c:finite-state-primes`, proof: "For fixed `R` and `J ⊂ [X, 2X)`, use centred
comparison and the table on the `O(H)` successful high intervals `J'`." For a block `[l_b, h_b)`
covered by the monotone intervals `[a_j, a_{j+1})` of Lemma `c:marker-failure` (3), with the
weight `w(n) ≤ B`:

`cfprU_block`: if the summand `F(n)` is the table `𝒯_{U(n)}(x_n)` of its image on the good
inputs, the image is constant on the good inputs of each piece, and on each piece every table
satisfies the class-mode evaluation `∑ w 𝒯_V(x_n) ≈ |piece| · main(V)` up to `E`, then the block
sum is `∑_{good pieces} |piece| · main(U_j)` (`U_j` the image of a good representative) up to
`2B · #bad + m E`, and the lengths of the good pieces add up to the block length up to `#bad`.

## The dyadic assembly of the prime evaluation

Paper, Theorem `c:finite-state-primes`, proof: "For fixed `R` and `J ⊂ [X, 2X)`, use centred
comparison and the table on the `O(H)` successful high intervals `J'`." An interval
`I = [m₁, m₂] ⊆ [1, X]` is cut along the dyadic blocks `[Y, 2Y)`, `√X ≤ Y ≤ X`, of
`CFOrbDyadic`; the initial range `[1, Y₀)`, `Y₀ ≤ 4√X`, is trivial. If every block (cut down
to `I`) is approximated by `∑_j ℓ_j 𝔐(r_j)` with lengths `ℓ_j` and representatives `r_j`, up
to `αY + β₀` (and the lengths add up to the block length up to `α'Y + β₀'`), then `I` is
approximated by the union of these families (`cfprU_dyadic`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- Paper: c:finite-state-primes (proof), one block with `O(H)` high intervals. -/
theorem cfprU_block {ι : Type} (a : ℕ → ℕ) (ha : Monotone a) (m lb hb : ℕ) (hlb : 1 ≤ lb)
    (h0 : a 0 ≤ lb) (hm : hb ≤ a m) (wt : ℕ → ℝ) (hwt0 : ∀ n, 0 ≤ wt n) {B : ℝ} (hB0 : 0 ≤ B)
    (hwtB : ∀ n ∈ Ico lb hb, wt n ≤ B) (Fb : ℕ → ℂ) (hFb : ∀ n, ‖Fb n‖ ≤ 1)
    (img : ℕ → ι) (tbl : ι → ℕ → ℂ) (htbl : ∀ V n, ‖tbl V n‖ ≤ 1)
    (good : ℕ → Prop) [DecidablePred good]
    (hU : ∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, ∀ n' ∈ cfOrbPiece a lb hb j, good n → good n' →
      img n = img n')
    (hFG : ∀ n ∈ Ico lb hb, good n → Fb n = tbl (img n) n)
    (main : ι → ℂ) {Ean : ℝ}
    (hcl : ∀ V, ∀ j < m, ‖∑ n ∈ cfOrbPiece a lb hb j, (wt n : ℂ) * tbl V n -
      ((cfOrbPiece a lb hb j).card : ℂ) * main V‖ ≤ Ean) :
    ∃ (G : Finset ℕ) (rep : ℕ → ℕ), (∀ j ∈ G, rep j ∈ Ico lb hb ∧ good (rep j)) ∧
      ‖∑ n ∈ Ico lb hb, (wt n : ℂ) * Fb n -
          ∑ j ∈ G, ((cfOrbPiece a lb hb j).card : ℂ) * main (img (rep j))‖ ≤
        2 * B * (((Ico lb hb).filter (fun n => ¬ good n)).card : ℝ) + m * Ean ∧
      ((Ico lb hb).card : ℝ) - ((Ico lb hb).filter (fun n => ¬ good n)).card ≤
        ∑ j ∈ G, ((cfOrbPiece a lb hb j).card : ℝ) ∧
      ∑ j ∈ G, ((cfOrbPiece a lb hb j).card : ℝ) ≤ (Ico lb hb).card := by
  classical
  set pc : ℕ → Finset ℕ := fun j => cfOrbPiece a lb hb j with hpc
  have hsub : ∀ j, ∀ n ∈ pc j, n ∈ Ico lb hb := by
    intro j n hn
    rw [hpc, cfOrb_mem_piece hlb] at hn
    exact mem_Ico.2 hn.2
  set G := (range m).filter (fun j => ∃ n ∈ pc j, good n) with hG
  set rep : ℕ → ℕ := fun j => if h : ∃ n ∈ pc j, good n then h.choose else 0 with hrepdef
  have hrep : ∀ j, (∃ n ∈ pc j, good n) → rep j ∈ pc j ∧ good (rep j) := by
    intro j h
    have e : rep j = h.choose := by
      simp only [hrepdef]
      split_ifs
      rfl
    rw [e]
    exact h.choose_spec
  -- indicator sums
  have hpiece : ∀ φ : ℕ → ℝ, ∑ n ∈ Ico lb hb, φ n = ∑ j ∈ range m, ∑ n ∈ pc j, φ n :=
    fun φ => cfOrb_piece a ha m lb hb hlb h0 hm φ
  set bad : ℕ → ℝ := fun n => if ¬ good n then 1 else 0 with hbad
  have hbadc : ∀ s : Finset ℕ, ∑ n ∈ s, bad n = ((s.filter (fun n => ¬ good n)).card : ℝ) :=
    fun s => by rw [hbad, Finset.sum_boole]
  have hcard : ∀ s : Finset ℕ, ∑ n ∈ s, (1 : ℝ) = (s.card : ℝ) := fun s => by
    rw [sum_const, nsmul_eq_mul, mul_one]
  have hbad0 : ∀ n, 0 ≤ bad n := fun n => by simp only [hbad]; split_ifs <;> norm_num
  refine ⟨G, rep, fun j hj => ?_, ?_, ?_, ?_⟩
  · have h := hrep j (mem_filter.1 hj).2
    exact ⟨hsub j _ h.1, h.2⟩
  · -- the block sum
    rw [cfOrb_piece a ha m lb hb hlb h0 hm (fun n => (wt n : ℂ) * Fb n), Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    have hj : ∀ j ∈ range m, ‖∑ n ∈ pc j, (wt n : ℂ) * Fb n -
        (if ∃ n ∈ pc j, good n then ((pc j).card : ℂ) * main (img (rep j)) else 0)‖ ≤
        2 * B * ∑ n ∈ pc j, bad n + Ean := by
      intro j hjm
      have hjm' : j < m := mem_range.1 hjm
      have hE0 : 0 ≤ Ean := (norm_nonneg _).trans (hcl (img lb) j hjm')
      by_cases hgj : ∃ n ∈ pc j, good n
      · rw [if_pos hgj]
        obtain ⟨hr1, hr2⟩ := hrep j hgj
        set V := img (rep j)
        have hs : ∑ n ∈ pc j, (wt n : ℂ) * Fb n - ((pc j).card : ℂ) * main V =
            ∑ n ∈ pc j, (wt n : ℂ) * (Fb n - tbl V n) +
              (∑ n ∈ pc j, (wt n : ℂ) * tbl V n - ((pc j).card : ℂ) * main V) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [hs]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hcl V j hjm'))
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt0 n)]
        by_cases hgn : good n
        · have hFn : Fb n = tbl V n := by
            rw [hFG n (hsub j n hn) hgn, hU j hjm' n hn (rep j) hr1 hgn hr2]
          rw [hFn, sub_self, norm_zero, mul_zero]
          exact mul_nonneg (by positivity) (hbad0 n)
        · have hb1 : bad n = 1 := by simp only [hbad, if_pos hgn]
          rw [hb1, mul_one]
          have h2 : ‖Fb n - tbl V n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hFb n, htbl V n])
          have h3 : wt n ≤ B := hwtB n (hsub j n hn)
          nlinarith [hwt0 n]
      · rw [if_neg hgj, sub_zero]
        have hall : ∀ n ∈ pc j, ¬ good n := fun n hn hgn => hgj ⟨n, hn, hgn⟩
        refine (norm_sum_le _ _).trans ?_
        have : ∀ n ∈ pc j, ‖(wt n : ℂ) * Fb n‖ ≤ 2 * B * bad n := by
          intro n hn
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt0 n)]
          have hb1 : bad n = 1 := by simp only [hbad, if_pos (hall n hn)]
          rw [hb1, mul_one]
          have h3 : wt n ≤ B := hwtB n (hsub j n hn)
          nlinarith [hFb n, norm_nonneg (Fb n), hwt0 n]
        refine (Finset.sum_le_sum this).trans ?_
        rw [← Finset.mul_sum]
        linarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hj).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hpiece, hbadc, sum_const, card_range,
      nsmul_eq_mul]
  · -- the lengths, lower bound
    rw [← hbadc, ← hcard, hpiece, hpiece, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hgj : ∃ n ∈ pc j, good n
    · rw [if_pos hgj, hcard]
      have : 0 ≤ ∑ n ∈ pc j, bad n := Finset.sum_nonneg fun n _ => hbad0 n
      linarith
    · rw [if_neg hgj]
      have hall : ∀ n ∈ pc j, bad n = 1 := fun n hn => by
        simp only [hbad]; rw [if_pos fun hgn => hgj ⟨n, hn, hgn⟩]
      rw [Finset.sum_congr rfl hall, sub_self]
  · -- the lengths, upper bound
    rw [← hcard, hpiece, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · rw [hcard]
    · exact Finset.sum_nonneg fun _ _ => zero_le_one

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open Finset

/-- A finset-indexed family as a `Fin m`-indexed family. -/
theorem cfprU_fin_reindex {α : Type} (s : Finset α) :
    ∃ (m : ℕ) (e : Fin m → α), (∀ k, e k ∈ s) ∧ (∀ f : α → ℂ, ∑ k, f (e k) = ∑ a ∈ s, f a) ∧
      (∀ f : α → ℝ, ∑ k, f (e k) = ∑ a ∈ s, f a) := by
  refine ⟨s.card, fun k => (s.equivFin.symm k).1, fun k => (s.equivFin.symm k).2,
    fun f => ?_, fun f => ?_⟩
  · rw [Equiv.sum_comp s.equivFin.symm (fun x => f x.1)]
    exact Finset.sum_coe_sort s f
  · rw [Equiv.sum_comp s.equivFin.symm (fun x => f x.1)]
    exact Finset.sum_coe_sort s f

/-- Cutting `[m₁, m₂]` along the monotone points `a_i`. -/
theorem cfprU_Icc_decomp {R : Type} [AddCommMonoid R] (a : ℕ → ℕ) (ha : Monotone a)
    (J m₁ m₂ : ℕ) (hm : m₂ < a (J + 1)) (f : ℕ → R) :
    ∑ n ∈ Icc m₁ m₂, f n = ∑ n ∈ (range (a 0)).filter (fun n => n ∈ Icc m₁ m₂), f n +
      ∑ i ∈ range (J + 1), ∑ n ∈ Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1)), f n := by
  classical
  have h1 : ∑ n ∈ Icc m₁ m₂, f n =
      ∑ n ∈ range (a (J + 1)), if n ∈ Icc m₁ m₂ then f n else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [h1, ← Finset.sum_range_add_sum_Ico _ (ha (Nat.zero_le (J + 1))),
    cfOrb_sum_Ico_mono a ha _ (J + 1), ← Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Ico, mem_Icc]
  omega

/-- Paper: c:finite-state-primes (proof), the dyadic assembly. -/
theorem cfprU_dyadic {X : ℝ} (hX : 4 ≤ X) (m₁ m₂ : ℕ) (hm₂ : (m₂ : ℝ) ≤ X)
    (F : ℕ → ℂ) {Bw : ℝ} (hF : ∀ n ∈ Icc m₁ m₂, ‖F n‖ ≤ Bw) (hBw : 0 ≤ Bw)
    (Main : ℕ → ℂ) (Good : ℕ → Prop) {α β₀ α' β₀' : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    (hblock : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X → ∀ lb hb : ℕ, ⌈Y⌉₊ ≤ lb → hb ≤ ⌈2 * Y⌉₊ →
      m₁ ≤ lb → hb ≤ m₂ + 1 →
      ∃ (G : Finset ℕ) (len rep : ℕ → ℕ), (∀ j ∈ G, Good (rep j)) ∧
        ‖∑ n ∈ Ico lb hb, F n - ∑ j ∈ G, (len j : ℂ) * Main (rep j)‖ ≤ α * Y + β₀ ∧
        |((Ico lb hb).card : ℝ) - ∑ j ∈ G, (len j : ℝ)| ≤ α' * Y + β₀') :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (vs : Fin m → ℕ), (∀ k, Good (vs k)) ∧ (∀ k, 0 ≤ lam k) ∧
      |∑ k, lam k - ((Icc m₁ m₂).card : ℝ)| ≤
        4 * Real.sqrt X + 1 + α' * (2 * X) +
          ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * β₀' ∧
      ‖∑ n ∈ Icc m₁ m₂, F n - ∑ k, (lam k : ℂ) * Main (vs k)‖ ≤
        (4 * Real.sqrt X + 1) * Bw + α * (2 * X) +
          ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * β₀ := by
  classical
  have hX0 : 0 < X := by linarith
  have hsq : 2 ≤ Real.sqrt X := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  set J := Nat.log 2 ⌊Real.sqrt X⌋₊ with hJ
  have hfl : ⌊Real.sqrt X⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have h2J : ((2 ^ J : ℕ) : ℝ) ≤ Real.sqrt X :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hfl : ((2 ^ J : ℕ) : ℝ) ≤ ⌊Real.sqrt X⌋₊).trans
      (Nat.floor_le (by positivity))
  have h2J' : Real.sqrt X / 4 < ((2 ^ J : ℕ) : ℝ) := by
    have h1 : ⌊Real.sqrt X⌋₊ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : Real.sqrt X - 1 < ⌊Real.sqrt X⌋₊ := Nat.sub_one_lt_floor _
    have h3 : (⌊Real.sqrt X⌋₊ : ℝ) < ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    rw [pow_succ] at h3
    linarith
  push_cast at h2J h2J'
  have hpJ : (0 : ℝ) < 2 ^ J := by positivity
  set Y₀ : ℝ := X / 2 ^ J with hY₀
  have hY₀0 : 0 < Y₀ := by positivity
  have hY₀sq : Real.sqrt X ≤ Y₀ := by
    rw [hY₀, le_div_iff₀ hpJ]
    calc Real.sqrt X * 2 ^ J ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left h2J (by positivity)
      _ = X := hsqX
  have hY₀4 : Y₀ ≤ 4 * Real.sqrt X := by
    rw [hY₀, div_le_iff₀ hpJ]
    nlinarith
  set a : ℕ → ℕ := fun i => ⌈Y₀ * 2 ^ i⌉₊ with ha
  have hamono : Monotone a := by
    intro i j hij
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hY₀0.le)
  have haJ : a (J + 1) = ⌈2 * X⌉₊ := by
    simp only [ha]
    congr 1
    rw [hY₀, pow_succ]
    field_simp
  have hm₂J : m₂ < a (J + 1) := by
    rw [haJ]
    have : (m₂ : ℝ) < ⌈2 * X⌉₊ := hm₂.trans_lt ((by linarith : X < 2 * X).trans_le (Nat.le_ceil _))
    exact_mod_cast this
  have hYi : ∀ i, i ≤ J → Real.sqrt X ≤ Y₀ * 2 ^ i ∧ Y₀ * 2 ^ i ≤ X := by
    intro i hi
    refine ⟨hY₀sq.trans (le_mul_of_one_le_right hY₀0.le (one_le_pow₀ (by norm_num))), ?_⟩
    calc Y₀ * 2 ^ i ≤ Y₀ * 2 ^ J :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hY₀0.le
      _ = X := by rw [hY₀]; field_simp
  have hai : ∀ i, a (i + 1) = ⌈2 * (Y₀ * 2 ^ i)⌉₊ := by
    intro i; simp only [ha]; congr 1; rw [pow_succ]; ring
  -- the block families
  have hb' : ∀ i : ℕ, ∃ (G : Finset ℕ) (len rep : ℕ → ℕ), i ≤ J →
      (∀ j ∈ G, Good (rep j)) ∧
      ‖∑ n ∈ Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1)), F n -
          ∑ j ∈ G, (len j : ℂ) * Main (rep j)‖ ≤ α * (Y₀ * 2 ^ i) + β₀ ∧
      |((Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1))).card : ℝ) - ∑ j ∈ G, (len j : ℝ)| ≤
        α' * (Y₀ * 2 ^ i) + β₀' := by
    intro i
    by_cases hi : i ≤ J
    · obtain ⟨G, len, rep, h1, h2, h3⟩ := hblock _ (hYi i hi).1 (hYi i hi).2
        (max (a i) m₁) (min (a (i + 1)) (m₂ + 1)) (le_max_left _ _)
        ((min_le_left _ _).trans (hai i).le) (le_max_right _ _) (min_le_right _ _)
      exact ⟨G, len, rep, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, 0, 0, fun h => absurd h hi⟩
  choose G len rep hG using hb'
  set Sg := (range (J + 1)).sigma G with hSg
  obtain ⟨m, e, he, hsumC, hsumR⟩ := cfprU_fin_reindex Sg
  -- the geometric sum of the scales
  have hgeom : ∑ i ∈ range (J + 1), Y₀ * 2 ^ i ≤ 2 * X := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    have : Y₀ * 2 ^ (J + 1) = 2 * X := by rw [hY₀, pow_succ]; field_simp
    have h2 : (0 : ℝ) < 2 ^ (J + 1) := by positivity
    rw [show ((2 : ℝ) ^ (J + 1) - 1) / (2 - 1) = 2 ^ (J + 1) - 1 by norm_num]
    nlinarith
  have hsmall : (((range (a 0)).filter (fun n => n ∈ Icc m₁ m₂)).card : ℝ) ≤
      4 * Real.sqrt X + 1 := by
    have h1 : ((range (a 0)).filter (fun n => n ∈ Icc m₁ m₂)).card ≤ a 0 :=
      (card_filter_le _ _).trans (card_range _).le
    have h2 : (a 0 : ℝ) ≤ Y₀ + 1 := by
      simp only [ha, pow_zero, mul_one]
      exact (Nat.ceil_lt_add_one hY₀0.le).le
    have h3 : ((((range (a 0)).filter (fun n => n ∈ Icc m₁ m₂)).card : ℕ) : ℝ) ≤ a 0 := by
      exact_mod_cast h1
    linarith
  refine ⟨m, fun k => (len (e k).1 (e k).2 : ℝ), fun k => rep (e k).1 (e k).2, fun k => ?_,
    fun k => Nat.cast_nonneg _, ?_, ?_⟩
  · have h := mem_sigma.1 (he k)
    exact (hG _ (Nat.lt_succ_iff.1 (mem_range.1 h.1))).1 _ h.2
  · -- the lengths
    rw [hsumR (fun x => (len x.1 x.2 : ℝ)), hSg, Finset.sum_sigma]
    have hc : ((Icc m₁ m₂).card : ℝ) = (((range (a 0)).filter (fun n => n ∈ Icc m₁ m₂)).card : ℝ) +
        ∑ i ∈ range (J + 1),
          ((Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1))).card : ℝ) := by
      have := cfprU_Icc_decomp a hamono J m₁ m₂ hm₂J (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      exact this
    rw [hc]
    have hb : ∀ i ∈ range (J + 1),
        |∑ j ∈ G i, (len i j : ℝ) - ((Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1))).card : ℝ)| ≤
          α' * (Y₀ * 2 ^ i) + β₀' := by
      intro i hi
      rw [abs_sub_comm]
      exact (hG i (Nat.lt_succ_iff.1 (mem_range.1 hi))).2.2
    have h1 : |∑ i ∈ range (J + 1), (∑ j ∈ G i, (len i j : ℝ) -
        ((Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1))).card : ℝ))| ≤
        α' * (2 * X) + ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * β₀' := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hgeom hα']
    have e : ∑ i ∈ range (J + 1), ∑ j ∈ G i, (len i j : ℝ) -
        ((((range (a 0)).filter (fun n => n ∈ Icc m₁ m₂)).card : ℝ) +
          ∑ i ∈ range (J + 1), ((Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1))).card : ℝ)) =
        ∑ i ∈ range (J + 1), (∑ j ∈ G i, (len i j : ℝ) -
          ((Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1))).card : ℝ)) -
        (((range (a 0)).filter (fun n => n ∈ Icc m₁ m₂)).card : ℝ) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h2 := abs_of_nonneg
      (Nat.cast_nonneg (((range (a 0)).filter (fun n => n ∈ Icc m₁ m₂)).card) : (0 : ℝ) ≤ _)
    linarith
  · -- the sums
    beta_reduce
    simp only [Complex.ofReal_natCast]
    rw [hsumC (fun x => (len x.1 x.2 : ℂ) * Main (rep x.1 x.2)), hSg, Finset.sum_sigma,
      cfprU_Icc_decomp a hamono J m₁ m₂ hm₂J F]
    have e : ∑ n ∈ (range (a 0)).filter (fun n => n ∈ Icc m₁ m₂), F n +
        ∑ i ∈ range (J + 1), ∑ n ∈ Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1)), F n -
        ∑ i ∈ range (J + 1), ∑ j ∈ G i, (len i j : ℂ) * Main (rep i j) =
        ∑ n ∈ (range (a 0)).filter (fun n => n ∈ Icc m₁ m₂), F n +
        ∑ i ∈ range (J + 1), (∑ n ∈ Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1)), F n -
          ∑ j ∈ G i, (len i j : ℂ) * Main (rep i j)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hA : ‖∑ n ∈ (range (a 0)).filter (fun n => n ∈ Icc m₁ m₂), F n‖ ≤
        (4 * Real.sqrt X + 1) * Bw := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ n ∈ (range (a 0)).filter (fun n => n ∈ Icc m₁ m₂), ‖F n‖ ≤ Bw :=
        fun n hn => hF n (mem_filter.1 hn).2
      refine (Finset.sum_le_sum h1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsmall hBw
    have hB : ‖∑ i ∈ range (J + 1), (∑ n ∈ Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1)), F n -
          ∑ j ∈ G i, (len i j : ℂ) * Main (rep i j))‖ ≤
        α * (2 * X) + ((J + 1 : ℕ) : ℝ) * β₀ := by
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ i ∈ range (J + 1),
          ‖∑ n ∈ Ico (max (a i) m₁) (min (a (i + 1)) (m₂ + 1)), F n -
            ∑ j ∈ G i, (len i j : ℂ) * Main (rep i j)‖ ≤ α * (Y₀ * 2 ^ i) + β₀ :=
        fun i hi => (hG i (Nat.lt_succ_iff.1 (mem_range.1 hi))).2.1
      refine (Finset.sum_le_sum hb).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hgeom hα]
    linarith

end GelfondSarnak.PisotNumeration
