import GelfondSarnak.PisotNumeration.CTermHyperTable
import GelfondSarnak.Pisot.TrialLattice

/-!
# The size of the hyperplane arrangement

Paper, Lemma `c:ray-tori` (hyperplane statement): the arrangement of `CTermHyperTable.lean`
has at most `L_max·d·4(2W + 7) + L_max(2W + 7)^d(h₀ + 1)((⌊β⌋₊ + 3)^{L_max} + 2)` members, where
`W` bounds the slopes of the box coordinates; with `‖V‖_∞ ≤ V_max` one may take
`W = |ι| D₀ A₀^R V_max`, `A₀` the growth constant of `A`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

variable {ι : Type} [Fintype ι]

namespace CTermSetup

variable {M : Automaton (⌊β⌋₊ + 1) S} (St : CTermSetup β M)

theorem fam1_card (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) (W : ℝ)
    (hW : ∀ l < Lmax, ∀ k, ∑ i, |St.bw V w l k i| ≤ W) :
    ((St.fam1 x0 V w Lmax).card : ℝ) ≤ Lmax * (dimP β * (4 * (2 * W + 7))) := by
  unfold fam1
  have h1 : ((((range Lmax).biUnion fun l => univ.biUnion fun k =>
      cTermBoxPlanes (St.bw V w l k) (St.bc x0 w l k) St.B.ε).card : ℕ) : ℝ) ≤
      ∑ l ∈ range Lmax, ∑ k : Fin (dimP β),
        ((cTermBoxPlanes (St.bw V w l k) (St.bc x0 w l k) St.B.ε).card : ℝ) := by
    exact_mod_cast card_biUnion_le.trans (Finset.sum_le_sum fun l _ => card_biUnion_le)
  refine h1.trans ?_
  calc _ ≤ ∑ _l ∈ range Lmax, ∑ _k : Fin (dimP β), (4 * (2 * W + 7)) := by
        refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun k _ => ?_
        refine (cterm_boxPlanes_card _ _ _).trans ?_
        have := hW l (Finset.mem_range.1 hl) k
        linarith
    _ = _ := by simp [Finset.sum_const, card_range]

theorem fam2_card (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) (W : ℝ)
    (_hW0 : 0 ≤ W) (hW : ∀ l < Lmax, ∀ k, ∑ i, |St.bw V w l k i| ≤ W) :
    ((St.fam2 x0 V w Lmax).card : ℝ) ≤
      Lmax * ((2 * W + 7) ^ dimP β * ((St.h₀ + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2))) := by
  unfold fam2
  have h1 : ((((range Lmax).biUnion fun l => (St.famE x0 V w l).biUnion fun e =>
      (range (St.h₀ + 1) ×ˢ (cTermCuts β l ∪ {0, 1})).image fun jq =>
        (St.rw' V w l, St.rc x0 w l e + (jq.1 : ℝ) / (St.c * β ^ l) - jq.2)).card : ℕ) : ℝ) ≤
      ∑ l ∈ range Lmax, ∑ _e ∈ St.famE x0 V w l,
        (((range (St.h₀ + 1) ×ˢ (cTermCuts β l ∪ {0, 1})).card : ℕ) : ℝ) := by
    exact_mod_cast card_biUnion_le.trans (Finset.sum_le_sum fun l _ =>
      card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_image_le))
  refine h1.trans ?_
  have hb1 : (1 : ℝ) ≤ (⌊β⌋₊ + 3 : ℝ) := by have := (⌊β⌋₊).cast_nonneg (α := ℝ); linarith
  calc _ ≤ ∑ _l ∈ range Lmax, (2 * W + 7) ^ dimP β *
        ((St.h₀ + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' := Finset.mem_range.1 hl
        rw [Finset.sum_const, nsmul_eq_mul]
        have hE : ((St.famE x0 V w l).card : ℝ) ≤ (2 * W + 7) ^ dimP β := by
          unfold famE
          rw [Fintype.card_piFinset]
          push_cast
          calc _ ≤ ∏ _k : Fin (dimP β), (2 * W + 7) :=
                Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ =>
                  (cterm_window_card _ _).trans (by linarith [hW l hl' k])
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hC : (((range (St.h₀ + 1) ×ˢ (cTermCuts β l ∪ {0, 1})).card : ℕ) : ℝ) ≤
            (St.h₀ + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2) := by
          rw [Finset.card_product, card_range]
          push_cast
          have hu := Finset.card_union_le (cTermCuts β l) ({0, 1} : Finset ℝ)
          have h2 : (({0, 1} : Finset ℝ).card) ≤ 2 := Finset.card_le_two
          have hc := cterm_cuts_card β l
          have hc' : ((cTermCuts β l ∪ {0, 1}).card : ℝ) ≤ (⌊β⌋₊ + 3 : ℝ) ^ l + 1 := by
            have : (cTermCuts β l ∪ {0, 1}).card ≤ (⌊β⌋₊ + 3) ^ l + 1 := by omega
            exact_mod_cast this
          have hpow : (⌊β⌋₊ + 3 : ℝ) ^ l ≤ (⌊β⌋₊ + 3 : ℝ) ^ Lmax :=
            pow_le_pow_right₀ hb1 hl'.le
          have : (0 : ℝ) ≤ St.h₀ + 1 := by positivity
          nlinarith
        have h0 : (0 : ℝ) ≤ ((St.famE x0 V w l).card : ℝ) := by positivity
        calc _ ≤ ((St.famE x0 V w l).card : ℝ) * ((St.h₀ + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2)) :=
              mul_le_mul_of_nonneg_left hC h0
          _ ≤ _ := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

theorem fam_card (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) (W : ℝ)
    (hW0 : 0 ≤ W) (hW : ∀ l < Lmax, ∀ k, ∑ i, |St.bw V w l k i| ≤ W) :
    ((St.fam x0 V w Lmax).card : ℝ) ≤ Lmax * (dimP β * (4 * (2 * W + 7))) +
      Lmax * ((2 * W + 7) ^ dimP β * ((St.h₀ + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2))) := by
  unfold fam
  have := Finset.card_union_le (St.fam1 x0 V w Lmax) (St.fam2 x0 V w Lmax)
  have h' : ((St.fam1 x0 V w Lmax ∪ St.fam2 x0 V w Lmax).card : ℝ) ≤
      (St.fam1 x0 V w Lmax).card + (St.fam2 x0 V w Lmax).card := by exact_mod_cast this
  linarith [St.fam1_card x0 V w Lmax W hW, St.fam2_card x0 V w Lmax W hW0 hW]

/-- The slope bound `∑_i |bw_{l,k,i}| ≤ |ι| D₀ A₀^R V_max`. -/
theorem bw_le {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (hA : ∀ (n : ℕ) (l : Fin (dimP β) → ℝ) (r : ℝ),
      (∀ k, |l k| ≤ r) → ∀ j, |(Amul^[n] l) j| ≤ A₀ ^ n * r)
    (V : Fin (dimP β) → ι → ℝ) (Vmax : ℝ) (hV : ∀ k i, |V k i| ≤ Vmax) (w l : ℕ)
    (k : Fin (dimP β)) :
    ∑ i, |St.bw V w l k i| ≤ Fintype.card ι * (St.D0 * (A₀ ^ St.R w * Vmax)) := by
  have hVm : 0 ≤ Vmax ∨ IsEmpty ι := by
    by_cases h : Nonempty ι
    · obtain ⟨i⟩ := h
      have hd : 0 < dimP β := by
        rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
      exact Or.inl ((abs_nonneg _).trans (hV ⟨0, hd⟩ i))
    · exact Or.inr (not_nonempty_iff.1 h)
  rcases hVm with hVm | hE
  · calc _ ≤ ∑ _i : ι, (St.D0 * (A₀ ^ St.R w * Vmax)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold bw
          rw [abs_mul, Nat.abs_cast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (hA _ _ Vmax (fun k' => hV k' i) k).trans ?_
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA₀ ?_) hVm
          unfold nl; omega
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simp [Finset.univ_eq_empty]

end CTermSetup

end GelfondSarnak.PisotNumeration
