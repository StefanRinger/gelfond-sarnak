import GelfondSarnak.PisotNumeration.CFOrbModes
import GelfondSarnak.PisotNumeration.CFOrbPeriodic

/-!
# One block of the proof of `c:finite-state-orbit`

Paper, proof of Theorem `c:finite-state-orbit`: "Lemma `c:marker-failure` reduces to `U`
constant on `O(H)` intervals off `O(XH^{−c₁}+H)` inputs ... On each common-torus class from
Lemma `c:ray-tori`, `x_v` is a coordinate of a common torus and the table is constant off `H^C`
hyperplanes."

* `cfOrb_piece`: a block `[l_b, h_b)` covered by monotone intervals `[a_j, a_{j+1})` splits into
  the pieces `[a_j, a_{j+1}) ∩ [l_b, h_b)`;
* `cfOrb_block_abstract`: if the summand agrees with a piecewise approximation off a bad set,
  the block sum is bounded by twice the bad set plus the piece bounds;
* `cfOrb_interval_bound`: on one piece, a periodic table of the torus point (which is, class by
  class modulo `T`, the common-torus point of the parameter) against the twisted weight
  (`cfOrb_class_bound` summed over the classes).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

/-! ### Covering a block by monotone intervals -/

theorem cfOrb_sum_Ico_mono {R : Type} [AddCommMonoid R] (a : ℕ → ℕ) (ha : Monotone a)
    (g : ℕ → R) (m : ℕ) :
    ∑ n ∈ Ico (a 0) (a m), g n = ∑ j ∈ range m, ∑ n ∈ Ico (a j) (a (j + 1)), g n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ico_consecutive _ (ha (Nat.zero_le m)) (ha (Nat.le_succ m))]

/-- The pieces `[a_j, a_{j+1}) ∩ [l_b, h_b)` of a block. -/
def cfOrbPiece (a : ℕ → ℕ) (lb hb j : ℕ) : Finset ℕ := Icc (max (a j) lb) (min (a (j + 1)) hb - 1)

theorem cfOrb_mem_piece {a : ℕ → ℕ} {lb hb j n : ℕ} (hlb : 1 ≤ lb) :
    n ∈ cfOrbPiece a lb hb j ↔ (a j ≤ n ∧ n < a (j + 1)) ∧ (lb ≤ n ∧ n < hb) := by
  unfold cfOrbPiece
  rw [mem_Icc]
  omega

theorem cfOrb_piece {R : Type} [AddCommMonoid R] (a : ℕ → ℕ) (ha : Monotone a) (m lb hb : ℕ)
    (hlb : 1 ≤ lb) (h0 : a 0 ≤ lb) (hm : hb ≤ a m) (g : ℕ → R) :
    ∑ n ∈ Ico lb hb, g n = ∑ j ∈ range m, ∑ n ∈ cfOrbPiece a lb hb j, g n := by
  classical
  have h1 : ∑ n ∈ Ico lb hb, g n = ∑ n ∈ Ico (a 0) (a m), if n ∈ Ico lb hb then g n else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [mem_filter, mem_Ico]
    omega
  rw [h1, cfOrb_sum_Ico_mono a ha _ m]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext n
  rw [mem_filter, cfOrb_mem_piece hlb, mem_Ico, mem_Ico]

/-- Paper, c:finite-state-orbit (proof): the block sum is twice the bad set plus the piece
bounds, if the summand agrees with the piecewise approximation off the bad set. -/
theorem cfOrb_block_abstract (a : ℕ → ℕ) (ha : Monotone a) (m lb hb : ℕ) (hlb : 1 ≤ lb)
    (h0 : a 0 ≤ lb) (hm : hb ≤ a m) (F : ℕ → ℂ) (G : ℕ → ℕ → ℂ) (bad : Finset ℕ)
    (hF : ∀ n, ‖F n‖ ≤ 1) (hG : ∀ j n, ‖G j n‖ ≤ 1)
    (hFG : ∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, n ∉ bad → F n = G j n)
    (α β₀ : ℝ)
    (hcl : ∀ j < m, ‖∑ n ∈ cfOrbPiece a lb hb j, G j n‖ ≤
      α * ((cfOrbPiece a lb hb j).card : ℝ) + β₀) :
    ‖∑ n ∈ Ico lb hb, F n‖ ≤ 2 * (bad.card : ℝ) + α * ((Ico lb hb).card : ℝ) + m * β₀ := by
  classical
  rw [cfOrb_piece a ha m lb hb hlb h0 hm F]
  have hcard : ((Ico lb hb).card : ℝ) = ∑ j ∈ range m, ((cfOrbPiece a lb hb j).card : ℝ) := by
    have := cfOrb_piece a ha m lb hb hlb h0 hm (fun _ => (1 : ℝ))
    simpa using this
  have hbad : ∑ j ∈ range m, ∑ n ∈ cfOrbPiece a lb hb j, (if n ∈ bad then (1 : ℝ) else 0) ≤
      bad.card := by
    rw [← cfOrb_piece a ha m lb hb hlb h0 hm (fun n => if n ∈ bad then (1 : ℝ) else 0),
      ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card (filter_subset_filter _ (fun n hn => hn) |>.trans
      (fun n hn => (mem_filter.1 hn).2))
  have hj : ∀ j ∈ range m, ‖∑ n ∈ cfOrbPiece a lb hb j, F n‖ ≤
      α * ((cfOrbPiece a lb hb j).card : ℝ) + β₀ +
        2 * ∑ n ∈ cfOrbPiece a lb hb j, (if n ∈ bad then (1 : ℝ) else 0) := by
    intro j hjm
    have hjm' : j < m := mem_range.1 hjm
    have hsplit : ∑ n ∈ cfOrbPiece a lb hb j, F n = ∑ n ∈ cfOrbPiece a lb hb j, G j n +
        ∑ n ∈ cfOrbPiece a lb hb j, (F n - G j n) := by
      rw [← sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (hcl j hjm') ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun n hn => ?_
    split_ifs with hb'
    · rw [mul_one]
      exact (norm_sub_le _ _).trans (by linarith [hF n, hG j n])
    · rw [hFG j hjm' n hn hb', sub_self, norm_zero, mul_zero]
  refine (norm_sum_le _ _).trans ((sum_le_sum hj).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_const,
    card_range, nsmul_eq_mul, hcard]
  linarith

/-! ### Bounds of the tables -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]
variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The terminal tables are bounded by the bound of the table. -/
theorem cfOrb_table_norm_le (St : CTermSetup β M) (tab : TermTable β S St.h₀)
    (htab : ∀ lw T, ‖tab lw T‖ ≤ 1) (U : Finset (S → S)) (t w : ℕ) (x : Fin (dimP β) → ℝ) :
    ‖St.table tab U t w x‖ ≤ 1 := by
  unfold CTermSetup.table CTermSetup.tableAt
  split_ifs
  · exact norm_orbitVal_le St.Fr U (fun T => htab _ T) _ _
  all_goals simp

omit [Fact (IsIntegral ℤ β)] [Fintype S] [DecidableEq S] in
theorem cfOrb_cylTable_norm_le {h₀ : ℕ} (o : S → ℂ) {Φ : (Fin h₀ → ℂ) → ℂ}
    (hΦ : ∀ y, ‖Φ y‖ ≤ 1) (lw : Fin h₀ → List (Fin (⌊β⌋₊ + 1))) (T : S → S) :
    ‖cylTable M o Φ lw T‖ ≤ 1 := hΦ _

/-! ### One piece -/

open Classical in
/-- Paper, c:finite-state-orbit (proof): on one piece, a periodic table of the torus point,
which on each class modulo `T` is the common-torus point of the parameter up to `ℤ^d`
(c:common-torus), against the twisted weight. -/
theorem cfOrb_interval_bound (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (s : ℕ) (hs : 1 ≤ s) (hd : 2 ≤ dimP β) (C : ℕ) (hC : 1 ≤ C) (k : ℕ) :
    ∃ (Kc c0 : ℝ) (A EM ET : ℕ), 0 < Kc ∧ 0 < c0 ∧ ∀ (X H : ℝ) (T : ℕ), 2 ≤ X → 2 ≤ H → 0 < T →
      (T : ℝ) * H ^ ET ≤ X ^ (1 / 8 : ℝ) →
      ∀ (g : (Fin (dimP β) → ℝ) → ℂ)
        (TP : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → (Fin (dimP β) → ℝ))
        (x : ℕ → Fin (dimP β) → ℝ),
      (∀ y, ‖g y‖ ≤ 1) → (∀ y (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y) →
      (∀ r < T, CTermPiecewise (fun θ => g (TP r θ)) (H ^ C)) →
      ∀ (lo up N : ℕ), 1 ≤ lo → (up : ℝ) ≤ X → (N : ℝ) ≤ X →
      (∀ n ∈ Icc lo up, ∃ z : Fin (dimP β) → ℤ,
        x n = TP (n % T) (cTermParam β s T n) + fun k => (z k : ℝ)) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ (cut : ProgressionCut) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
        ‖∑ n ∈ (Icc lo up).filter (fun n => n ∈ cut.indices N),
            (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g (x n)‖ ≤
          2 * cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) * (H ^ (6 * C))⁻¹ *
              ((Icc lo up).card : ℝ) +
            T * (H ^ EM * (Kc * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) := by
  obtain ⟨Kc, c0, A, EM, ET, hKc, hc0, hcl⟩ := cfOrb_class_bound (β := β) hGRH s hs hd C hC k
  refine ⟨Kc, c0, A, EM, ET, hKc, hc0, ?_⟩
  intro X H T hX hH hT hTH g TP x hg1 hper hpw lo up N hlo hup hN hx u hu cut Q₀ hQ₀
  have hmaps : ∀ n ∈ (Icc lo up).filter (fun n => n ∈ cut.indices N), n % T ∈ range T :=
    fun n _ => mem_range.2 (Nat.mod_lt _ hT)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  have hr : ∀ r ∈ range T,
      ‖∑ n ∈ ((Icc lo up).filter (fun n => n ∈ cut.indices N)).filter (fun n => n % T = r),
          (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g (x n)‖ ≤
        2 * cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) * (H ^ (6 * C))⁻¹ *
            (((Icc lo up).filter (fun n => n % T = r)).card : ℝ) +
          H ^ EM * (Kc * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A) := by
    intro r hrT
    have hr' : r < T := mem_range.1 hrT
    have e : ∑ n ∈ ((Icc lo up).filter (fun n => n ∈ cut.indices N)).filter
        (fun n => n % T = r), (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g (x n) =
        ∑ n ∈ ((Icc lo up).filter (fun n => n % T = r)).filter (fun n => n ∈ cut.indices N),
          (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * (fun θ => g (TP r θ)) (cTermParam β s T n) := by
      rw [Finset.filter_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 := mem_filter.1 (mem_filter.1 hn).1
      obtain ⟨z, hz⟩ := hx n hn1.1
      rw [hz, hper, hn1.2]
    rw [e]
    exact hcl X H T hX hH hT hTH _ (fun θ => hg1 _) (hpw r hr') lo up r N hlo hup hN hr' u hu
      cut Q₀ hQ₀
  refine (sum_le_sum hr).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hc : ∑ r ∈ range T, (((Icc lo up).filter (fun n => n % T = r)).card : ℝ) =
      ((Icc lo up).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun n => n % T) (t := range T)
      (fun n _ => mem_range.2 (Nat.mod_lt _ hT))]
    push_cast
    rfl
  rw [hc]

/-! ### One block -/

open Classical in
/-- Paper, c:finite-state-orbit (proof), one block `[l_b, h_b)`: the orbit expectations
`F̄(v_n)` agree with the tables `𝒯_{U(n)}(x_n)` off the failures (c:finite-tail), the image
`U(n)` is constant on the pieces off `E` (c:marker-failure (3)), the torus points are
common-torus points class by class (c:common-torus) and the tables pull back to functions
constant off `H^C` hyperplanes (c:ray-tori (4)). -/
theorem cfOrb_block_glue (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (s : ℕ) (hs : 1 ≤ s) (hd : 2 ≤ dimP β) (C : ℕ) (hC : 1 ≤ C) (k : ℕ) :
    ∃ (Kc c0 : ℝ) (A EM ET : ℕ), 0 < Kc ∧ 0 < c0 ∧ ∀ (X H : ℝ) (T : ℕ), 2 ≤ X → 2 ≤ H → 0 < T →
      (T : ℝ) * H ^ ET ≤ X ^ (1 / 8 : ℝ) →
      ∀ {ι : Type} (Fb : ℕ → ℂ) (img : ℕ → ι) (tbl : ι → (Fin (dimP β) → ℝ) → ℂ)
        (TP : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → (Fin (dimP β) → ℝ))
        (x : ℕ → Fin (dimP β) → ℝ),
      (∀ n, ‖Fb n‖ ≤ 1) → (∀ V y, ‖tbl V y‖ ≤ 1) →
      (∀ V y (z : Fin (dimP β) → ℤ), tbl V (y + fun k => (z k : ℝ)) = tbl V y) →
      (∀ V, ∀ r < T, CTermPiecewise (fun θ => tbl V (TP r θ)) (H ^ C)) →
      (∀ n, 1 ≤ n → ∃ z : Fin (dimP β) → ℤ,
        x n = TP (n % T) (cTermParam β s T n) + fun k => (z k : ℝ)) →
      ∀ (lb hb m : ℕ) (a : ℕ → ℕ) (E Fail : Finset ℕ), 1 ≤ lb → (hb : ℝ) ≤ X + 1 → Monotone a →
      a 0 ≤ lb → hb ≤ a m →
      (∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, ∀ n' ∈ cfOrbPiece a lb hb j, n ∉ E → n' ∉ E →
        img n = img n') →
      ∀ (N : ℕ), (N : ℝ) ≤ X → ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ (cut : ProgressionCut) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      (∀ n ∈ cut.indices N, n ∉ Fail → Fb n = tbl (img n) (x n)) →
        ‖∑ n ∈ Ico lb hb, (if n ∈ cut.indices N then
            (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * Fb n else 0)‖ ≤
          2 * ((Fail.card : ℝ) + E.card) +
            2 * cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) * (H ^ (6 * C))⁻¹ *
              ((Ico lb hb).card : ℝ) +
            m * (T * (H ^ EM * (Kc * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A))) := by
  obtain ⟨Kc, c0, A, EM, ET, hKc, hc0, hint⟩ := cfOrb_interval_bound (β := β) hGRH s hs hd C hC k
  refine ⟨Kc, c0, A, EM, ET, hKc, hc0, ?_⟩
  intro X H T hX hH hT hTH ι Fb img tbl TP x hFb htbl hper hpw hx lb hb m a E Fail hlb hhb ha
    h0 hm hU N hN u hu cut Q₀ hQ₀ hgood
  have hH0 : 0 < H := by linarith
  have hu1 : ∀ n, ‖(u.value n : ℂ) * eR (Q₀.eval (n : ℝ))‖ ≤ 1 := fun n => by
    rw [norm_mul, cfOrb_eR_eq, norm_ePhase, mul_one]; exact cfOrb_signed_norm_le hu n
  set rep : ℕ → ℕ := fun j =>
    if h : ∃ n, n ∈ cfOrbPiece a lb hb j ∧ n ∉ E then h.choose else 0 with hrep
  set G : ℕ → ℕ → ℂ := fun j n => if n ∈ cut.indices N then
    (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * tbl (img (rep j)) (x n) else 0 with hGdef
  have hrepU : ∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, n ∉ E → img n = img (rep j) := by
    intro j hj n hn hnE
    have hex : ∃ n, n ∈ cfOrbPiece a lb hb j ∧ n ∉ E := ⟨n, hn, hnE⟩
    have hspec := hex.choose_spec
    have : rep j = hex.choose := by simp only [hrep, dif_pos hex]
    rw [this]
    exact hU j hj n hn _ hspec.1 hnE hspec.2
  have hF1 : ∀ n, ‖(if n ∈ cut.indices N then
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * Fb n else 0)‖ ≤ 1 := by
    intro n
    split_ifs
    · rw [norm_mul]; exact mul_le_one₀ (hu1 n) (norm_nonneg _) (hFb n)
    · simp
  have hG1 : ∀ j n, ‖G j n‖ ≤ 1 := by
    intro j n
    simp only [hGdef]
    split_ifs
    · rw [norm_mul]; exact mul_le_one₀ (hu1 n) (norm_nonneg _) (htbl _ _)
    · simp
  have hFG : ∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, n ∉ Fail ∪ E →
      (if n ∈ cut.indices N then (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * Fb n else 0) =
        G j n := by
    intro j hj n hn hbad
    rw [mem_union, not_or] at hbad
    simp only [hGdef]
    split_ifs with hc
    · rw [hgood n hc hbad.1, hrepU j hj n hn hbad.2]
    · rfl
  have hcl : ∀ j < m, ‖∑ n ∈ cfOrbPiece a lb hb j, G j n‖ ≤
      2 * cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) * (H ^ (6 * C))⁻¹ *
          ((cfOrbPiece a lb hb j).card : ℝ) +
        T * (H ^ EM * (Kc * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) := by
    intro j _
    have e : ∑ n ∈ cfOrbPiece a lb hb j, G j n =
        ∑ n ∈ (cfOrbPiece a lb hb j).filter (fun n => n ∈ cut.indices N),
          (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * tbl (img (rep j)) (x n) := by
      rw [Finset.sum_filter]
    rw [e]
    have hup : ((min (a (j + 1)) hb - 1 : ℕ) : ℝ) ≤ X := by
      have : min (a (j + 1)) hb - 1 ≤ hb - 1 := by omega
      have h2 : ((hb - 1 : ℕ) : ℝ) ≤ X := by
        rcases Nat.eq_zero_or_pos hb with h | h
        · rw [h]; simp; linarith
        · rw [Nat.cast_sub h]; push_cast; linarith
      exact (Nat.cast_le.2 this).trans h2
    exact hint X H T hX hH hT hTH (tbl (img (rep j))) TP x (htbl _) (hper _) (hpw _)
      (max (a j) lb) (min (a (j + 1)) hb - 1) N (le_max_of_le_right hlb) hup hN
      (fun n hn => hx n (le_trans (le_max_of_le_right hlb) (mem_Icc.1 hn).1)) u hu cut Q₀ hQ₀
  have hab := cfOrb_block_abstract a ha m lb hb hlb h0 hm _ G (Fail ∪ E) hF1 hG1 hFG _ _ hcl
  refine hab.trans ?_
  have hcu : ((Fail ∪ E).card : ℝ) ≤ Fail.card + E.card := by
    exact_mod_cast card_union_le Fail E
  linarith

end GelfondSarnak.PisotNumeration
