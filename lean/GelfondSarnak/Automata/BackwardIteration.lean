import GelfondSarnak.Automata.BlockContraction
import GelfondSarnak.Carry.Iteration

/-!
# Uniform finite-state losses and backward block iteration

The strict loss is made uniform over all finite incoming arrays before
iteration begins. It is obtained from actual distinct comparison choices
with one outgoing array and a trivial common fixed space. The iteration
itself retains the original average over all input choices at each block.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {J T D E : Type*} [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Paper: b:finite-window. An arbitrary backward block loses no
norm, with all outgoing arrays and all input choices retained. -/
theorem blockRowAverage_norm_le (U : J → E ≃ₗᵢ[ℝ] E)
    (outgoing : J → T) (row : T → E) (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ t, ‖row t‖ ≤ B) : ‖blockRowAverage U outgoing row‖ ≤ B := by
  have hcard : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hsum : ‖∑ j, (U j).symm (row (outgoing j))‖ ≤ (Fintype.card J : ℝ) * B := by
    calc
      _ ≤ ∑ j, ‖(U j).symm (row (outgoing j))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ => by simpa using hrow (outgoing j)
      _ = _ := by simp
  calc
    ‖blockRowAverage U outgoing row‖ = (Fintype.card J : ℝ)⁻¹ *
        ‖∑ j, (U j).symm (row (outgoing j))‖ := by
      simp only [blockRowAverage, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hcard)]
    _ ≤ (Fintype.card J : ℝ)⁻¹ * ((Fintype.card J : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard)
    _ ≤ B := by
      by_cases hzero : (Fintype.card J : ℝ) = 0
      · simpa only [hzero, inv_zero, zero_mul] using hB
      · rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]

private theorem finite_positive_lower_bound {C : Type*}
    (s : Finset C) (f : C → ℝ) (hpos : ∀ c ∈ s, 0 < f c) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ c ∈ s, delta ≤ f c := by
  revert hpos
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, by norm_num, by simp⟩
  | @insert c s hcs ih =>
      intro hpos
      obtain ⟨delta, hdelta, hbound⟩ := ih (fun d hd => hpos d (by simp [hd]))
      refine ⟨min (f c) delta, lt_min (hpos c (by simp)) hdelta, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hbound d hd)

/-- Paper: b:finite-window. The gap is uniform over the actual finite
configuration type, which includes every incoming image/carry array.
Each good configuration supplies a finite set of distinct numerical
choices with a common outgoing array and no common nonzero vector fixed
by their left quotients. The cap is fixed before the iteration. -/
theorem blockRowAverage_finite_uniform_gap {C : Type*} [Fintype C]
    [StrictConvexSpace ℝ E] [FiniteDimensional ℝ E]
    (U : C → J → E ≃ₗᵢ[ℝ] E) (outgoing : C → J → T) (good : C → Prop)
    (cap : ℝ) (hcap : 0 < cap)
    (hcomparison : ∀ c, good c →
      ∃ (P : Finset J), P.Nonempty ∧ ∃ target : T,
        (∀ j ∈ P, outgoing c j = target) ∧
        ∀ x : E, (∀ i j : P, U c i.val ((U c j.val).symm x) = x) → x = 0) :
    ∃ g : ℝ, 0 < g ∧ g ≤ cap ∧ g ≤ 1 ∧
      ∀ c, good c → ∀ (row : T → E) (B : ℝ), 0 ≤ B →
        (∀ t, ‖row t‖ ≤ B) → ‖blockRowAverage (U c) (outgoing c) row‖ ≤ (1 - g) * B := by
  have hex (c : C) : ∃ rho : ℝ, 0 ≤ rho ∧ rho < 1 ∧
      ∀ (row : T → E) (B : ℝ), 0 ≤ B → (∀ t, ‖row t‖ ≤ B) →
        good c → ‖blockRowAverage (U c) (outgoing c) row‖ ≤ rho * B := by
    by_cases hc : good c
    · obtain ⟨P, hP, target, hout, hfix⟩ := hcomparison c hc
      obtain ⟨rho, hrho0, hrho1, hbound⟩ :=
        blockRowAverage_strict_gap (U c) (outgoing c) P hP target hout hfix
      exact ⟨rho, hrho0, hrho1, fun row B hB hrow _ => hbound row B hB hrow⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun _ _ _ _ h => False.elim (hc h)⟩
  choose rho hrho0 hrho1 hbound using hex
  obtain ⟨delta, hdelta, hsmall⟩ := finite_positive_lower_bound Finset.univ
    (fun c => 1 - rho c) (fun c _ => sub_pos.mpr (hrho1 c))
  let g := min cap (min 1 delta)
  have hg : 0 < g := lt_min hcap (lt_min zero_lt_one hdelta)
  have hgdelta : g ≤ delta := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g, hg, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro c hc row B hB hrow
  have hrho : rho c ≤ 1 - g := by
    have h := hgdelta.trans (hsmall c (Finset.mem_univ c))
    linarith
  exact (hbound c row B hB hrow hc).trans (mul_le_mul_of_nonneg_right hrho hB)

/-- The literal backward operator for one block and one incoming array. -/
def backwardRowStep (U : D → T → J → E ≃ₗᵢ[ℝ] E)
    (outgoing : D → T → J → T) (d : D) (row : T → E) (t : T) : E :=
  blockRowAverage (U d t) (outgoing d t) row

/-- Low-to-high iteration of the actual finite backward block averages. -/
def backwardRowIterate (U : D → T → J → E ≃ₗᵢ[ℝ] E)
    (outgoing : D → T → J → T) : List D → (T → E) → T → E
  | [], row => row
  | d :: ds, row => backwardRowStep U outgoing d (backwardRowIterate U outgoing ds row)

/-- The number of blocks satisfying all their original good tests. -/
def backwardGoodBlockCount (good : D → Prop) (ds : List D) : ℕ :=
  (ds.filter fun d => good d).length

theorem backwardGoodBlockCount_cons (good : D → Prop) (d : D) (ds : List D) :
    backwardGoodBlockCount good (d :: ds) =
      (if good d then 1 else 0) + backwardGoodBlockCount good ds := by
  by_cases hd : good d <;> simp [backwardGoodBlockCount, hd, Nat.add_comm]

/-- Paper: b:finite-window. Every successful complete block gives
one factor of the same uniform loss. Every other block has norm at most
one, with no restriction on its outgoing array. -/
theorem norm_backwardRowIterate_le (U : D → T → J → E ≃ₗᵢ[ℝ] E)
    (outgoing : D → T → J → T) (good : D → Prop) (g : ℝ)
    (hg : g ≤ 1)
    (hstep : ∀ d, good d → ∀ (row : T → E) (B : ℝ), 0 ≤ B →
      (∀ t, ‖row t‖ ≤ B) → ∀ t, ‖backwardRowStep U outgoing d row t‖ ≤ (1 - g) * B)
    (ds : List D) (row : T → E) (B : ℝ) (hB : 0 ≤ B) (hrow : ∀ t, ‖row t‖ ≤ B)
    (t : T) :
    ‖backwardRowIterate U outgoing ds row t‖ ≤
      (1 - g) ^ backwardGoodBlockCount good ds * B := by
  have hfactor : 0 ≤ 1 - g := sub_nonneg.mpr hg
  induction ds generalizing t with
  | nil => simpa [backwardRowIterate, backwardGoodBlockCount] using hrow t
  | cons d ds ih =>
      have hnext : ∀ t, ‖backwardRowIterate U outgoing ds row t‖ ≤
          (1 - g) ^ backwardGoodBlockCount good ds * B := ih
      have hnext0 : 0 ≤ (1 - g) ^ backwardGoodBlockCount good ds * B :=
        mul_nonneg (pow_nonneg hfactor _) hB
      by_cases hd : good d
      · have h := hstep d hd (backwardRowIterate U outgoing ds row) _ hnext0 hnext t
        simpa only [backwardRowIterate, backwardGoodBlockCount_cons, if_pos hd,
          pow_add, pow_one, mul_assoc] using h
      · have h := blockRowAverage_norm_le (U d t) (outgoing d t)
          (backwardRowIterate U outgoing ds row) _ hnext0 hnext
        simpa only [backwardRowIterate, backwardRowStep, backwardGoodBlockCount_cons,
          if_neg hd, zero_add] using h

/-- Paper: b:finite-window. The complete finite family yields one
strict positive capped loss for all incoming arrays and all block lists.
The finite-comparison hypothesis is the geometric group input; it does
not assume the finished window inequality. The zero centered-space case
is included by the same finite-dimensional argument. -/
theorem exists_uniform_backward_decay [Fintype D] [Fintype T]
    [StrictConvexSpace ℝ E] [FiniteDimensional ℝ E]
    (U : D → T → J → E ≃ₗᵢ[ℝ] E) (outgoing : D → T → J → T)
    (good : D → Prop) (cap : ℝ) (hcap : 0 < cap)
    (hcomparison : ∀ d, good d → ∀ t,
      ∃ (P : Finset J), P.Nonempty ∧ ∃ target : T,
        (∀ j ∈ P, outgoing d t j = target) ∧
        ∀ x : E, (∀ i j : P, U d t i.val ((U d t j.val).symm x) = x) → x = 0) :
    ∃ g : ℝ, 0 < g ∧ g ≤ cap ∧ g ≤ 1 ∧
      ∀ (ds : List D) (row : T → E), (∀ t, ‖row t‖ ≤ 1) → ∀ t,
        ‖backwardRowIterate U outgoing ds row t‖ ≤
          Real.exp (-g * (backwardGoodBlockCount good ds : ℝ)) := by
  obtain ⟨g, hg0, hgcap, hg1, hgap⟩ := blockRowAverage_finite_uniform_gap
    (C := D × T) (fun dt => U dt.1 dt.2) (fun dt => outgoing dt.1 dt.2)
    (fun dt => good dt.1) cap hcap (fun dt hd => hcomparison dt.1 hd dt.2)
  refine ⟨g, hg0, hgcap, hg1, ?_⟩
  intro ds row hrow t
  have hstep : ∀ d, good d → ∀ (f : T → E) (B : ℝ), 0 ≤ B →
      (∀ u, ‖f u‖ ≤ B) → ∀ u, ‖backwardRowStep U outgoing d f u‖ ≤ (1 - g) * B := by
    intro d hd f B hB hf u
    exact hgap (d, u) hd f B hB hf
  have hiter := norm_backwardRowIterate_le U outgoing good g hg1 hstep ds row 1
    (by norm_num) hrow t
  have hpower := one_sub_pow_le_exp_neg_mul g hg1 (backwardGoodBlockCount good ds)
  calc
    _ ≤ (1 - g) ^ backwardGoodBlockCount good ds := by
      simpa only [mul_one] using hiter
    _ ≤ _ := hpower

end
end GelfondSarnak.Automata
