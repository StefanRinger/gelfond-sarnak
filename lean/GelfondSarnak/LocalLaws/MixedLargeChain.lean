import GelfondSarnak.LocalLaws.MixedLargeBox
import GelfondSarnak.LocalLaws.MixedLargeTransfer

/-!
# Mixed character bounds: the chain to Theorem `cllt:jointlarge`

Paper, Appendix `pisot-laws.tex`, Theorem `cllt:jointlarge` (Mixed character bounds), proof:
Sections `cllt:mixed-translation`, `cllt:mixed-tests`, `cllt:jointtree`. The last step: "In the
single-position case take the stronger of the two estimates. This proves Theorem
`cllt:jointlarge`."

* `mixedJointLarge_of_box`, `mixedJointLargeSingle_of_box`, `mixedCharacter_of_box`: the
  statements of `cllt:jointlarge` from the box bounds (`MixedBoxBoundsStatement`) and the
  arithmetic transfer `mixedTransfer_holds` (proved, no hypothesis).
* `mixedJointLarge_of`, `mixedJointLargeSingle_of`, `mixedCharacter_of`: the same from the
  interfaces of `MixedLargeInterfaces` (sampling and local statements of cases Z and Q).

Only case Z is needed for `MixedJointLargeStatement`; `MixedJointLargeSingleStatement` needs
both cases (its first bound is case Z with `r = 1`, `S_z = S_1 = {0}`, its second bound is
case Q).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Arithmetic GelfondSarnak.Transfer

/-- The bound `C X log⁶(2X) exp(−c D² log X)` is monotone in the constants. -/
theorem mixed_bound_mono {X c c' C C' D v : ℝ} (hX : 2 ≤ X) (hc : c' ≤ c) (hC : C ≤ C')
    (hC0 : 0 ≤ C) (hv : v ≤ C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * D ^ 2 * Real.log X))) :
    v ≤ C' * X * Real.log (2 * X) ^ 6 * Real.exp (-(c' * D ^ 2 * Real.log X)) := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log (2 * X) ^ 6 := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    positivity
  have he : Real.exp (-(c * D ^ 2 * Real.log X)) ≤ Real.exp (-(c' * D ^ 2 * Real.log X)) := by
    refine Real.exp_le_exp.mpr ?_
    have : c' * D ^ 2 * Real.log X ≤ c * D ^ 2 * Real.log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hlog
    linarith
  refine hv.trans ?_
  have h1 : C * X * Real.log (2 * X) ^ 6 ≤ C' * X * Real.log (2 * X) ^ 6 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hX0.le) hL
  calc C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * D ^ 2 * Real.log X))
      ≤ C' * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * D ^ 2 * Real.log X)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ C' * X * Real.log (2 * X) ^ 6 * Real.exp (-(c' * D ^ 2 * Real.log X)) :=
        mul_le_mul_of_nonneg_left he
          (mul_nonneg (mul_nonneg (hC0.trans hC) hX0.le) hL)

/-- Uniform constants over a finite nonempty index set (smallest `c`, largest `C`). -/
theorem mixed_uniform_constants {ι : Type} [Fintype ι] [Nonempty ι] (Prp : ℝ → ℝ → ι → Prop)
    (hmono : ∀ c c' C C' i, 0 < c' → c' ≤ c → C ≤ C' → 0 ≤ C → Prp c C i → Prp c' C' i)
    (h : ∀ i, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ Prp c C i) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Prp c C i := by
  classical
  choose c hc C hC hP using h
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne c, (Finset.lt_inf'_iff hne).2 fun i _ => hc i,
    Finset.univ.sup' hne C, (hC (Classical.arbitrary ι)).trans
      (Finset.le_sup' C (Finset.mem_univ _)), fun i => ?_⟩
  exact hmono (c i) _ (C i) _ i ((Finset.lt_inf'_iff hne).2 fun i _ => hc i)
    (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.le_sup' C (Finset.mem_univ i)) (hC i) (hP i)

/-- Paper: Theorem `cllt:jointlarge`, eq. `cllt:jointbound`, from the box bounds of case Z and
the arithmetic transfer. -/
theorem mixedJointLarge_of_box
    (hB : ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
      ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
      (2 ≤ P.natDegree ∨ Sz.card = 1) → ∀ d₀ : ℕ,
        ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 8 ∧ 0 < κ ∧
          ∀ j₀ ∈ Sz, MixedBoxBounds P q Sz S d₀ (fun θ _ => distZ (θ j₀)) bexp κ Cb Z₀) :
    MixedJointLargeStatement := by
  intro P hPI hP1 hlead r q hq hqi Sz S hSz hSa hcase d₀
  obtain ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ, hbox⟩ :=
    hB P hPI hP1 hlead r q hq hqi Sz S hSz hSa hcase (d₀ + 1)
  have : Nonempty {j // j ∈ Sz} := ⟨⟨hSz.choose, hSz.choose_spec⟩⟩
  obtain ⟨c, hc, C, hC, hall⟩ := mixed_uniform_constants
    (fun c C (j : {j // j ∈ Sz}) =>
      ∀ X : ℝ, 2 ≤ X → ∀ (w : Targets.ArithmeticWeight) (cut : Targets.ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ d₀ →
        ‖mixedCharSum P q Sz S θ α D w cut X‖ ≤
          C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * distZ (θ j) ^ 2 * Real.log X)))
    (fun c c' C C' j _ hcc hCC hC0 h X hX w cut hl hu θ α D hD =>
      mixed_bound_mono hX hcc hCC hC0 (h X hX w cut hl hu θ α D hD))
    (fun j => mixedTransfer_holds P hPI hP1 hlead r q hq Sz S d₀ (fun θ _ => distZ (θ j))
      (fun θ _ => mixed_distZ_mem _) bexp κ Cb Z₀ hb0 hb1 hκ (hbox j j.2))
  exact ⟨c, hc, C, hC, fun X hX w cut hl hu θ α D hD j₀ hj₀ =>
    hall ⟨j₀, hj₀⟩ X hX w cut hl hu θ α D hD⟩

/-- Paper: Theorem `cllt:jointlarge`, last sentence, from the box bounds (both cases) and the
arithmetic transfer: "In the single-position case take the stronger of the two estimates." -/
theorem mixedJointLargeSingle_of_box (hB : MixedBoxBoundsStatement) :
    MixedJointLargeSingleStatement := by
  intro P hPI hP1 hlead q hq d₀
  have hZ := mixedJointLarge_of_box hB.1 P hPI hP1 hlead 1 (fun _ => q) (fun _ => hq)
    (fun a b _ => Subsingleton.elim a b) {0} (fun _ => {0}) (Finset.singleton_nonempty 0)
    (fun _ => Finset.singleton_nonempty 0) (Or.inr (Finset.card_singleton 0)) d₀
  obtain ⟨c₁, hc₁, C₁, hC₁, h₁⟩ := hZ
  obtain ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ, hbox⟩ := hB.2 P hPI hP1 hlead q hq (d₀ + 1)
  obtain ⟨c₂, hc₂, C₂, hC₂, h₂⟩ := mixedTransfer_holds P hPI hP1 hlead 1 (fun _ => q)
    (fun _ => hq) {0} (fun _ => {0}) d₀ (fun _ α => distZ (((q : ℝ) - 1) * α 0 0))
    (fun _ _ => mixed_distZ_mem _) bexp κ Cb Z₀ hb0 hb1 hκ hbox
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, le_max_of_le_left hC₁,
    fun X hX w cut hl hu θ α D hD => ⟨?_, ?_⟩⟩
  · exact mixed_bound_mono hX (min_le_left _ _) (le_max_left _ _) hC₁
      (h₁ X hX w cut hl hu (fun _ => θ) (fun _ _ => α) D hD 0 (Finset.mem_singleton_self 0))
  · exact mixed_bound_mono hX (min_le_right _ _) (le_max_right _ _) hC₂
      (h₂ X hX w cut hl hu (fun _ => θ) (fun _ _ => α) D hD)

/-- Paper: Theorem `cllt:jointlarge`, both assertions, from the box bounds. -/
theorem mixedCharacter_of_box (hB : MixedBoxBoundsStatement) : MixedCharacterStatement :=
  ⟨mixedJointLarge_of_box hB.1, mixedJointLargeSingle_of_box hB⟩

/-- Paper: Theorem `cllt:jointlarge`, eq. `cllt:jointbound`, from the sampling and the local
statement of case Z. -/
theorem mixedJointLarge_of (hSZ : MixedSamplingStatementZ) (hLZ : MixedLocalStatementZ) :
    MixedJointLargeStatement :=
  mixedJointLarge_of_box (mixedBoxBoundsZ_of hSZ hLZ)

/-- Paper: Theorem `cllt:jointlarge`, last sentence, from the interfaces of cases Z and Q. -/
theorem mixedJointLargeSingle_of (hSZ : MixedSamplingStatementZ) (hLZ : MixedLocalStatementZ)
    (hSQ : MixedSamplingStatementQ) (hLQ : MixedLocalStatementQ) :
    MixedJointLargeSingleStatement :=
  mixedJointLargeSingle_of_box (mixedBoxBounds_of hSZ hLZ hSQ hLQ)

/-- Paper: Theorem `cllt:jointlarge`, both assertions, from the interfaces of cases Z and Q. -/
theorem mixedCharacter_of (hSZ : MixedSamplingStatementZ) (hLZ : MixedLocalStatementZ)
    (hSQ : MixedSamplingStatementQ) (hLQ : MixedLocalStatementQ) : MixedCharacterStatement :=
  mixedCharacter_of_box (mixedBoxBounds_of hSZ hLZ hSQ hLQ)

end GelfondSarnak.LocalLaws
