import GelfondSarnak.Morphic.OAIRetainedCongr
import GelfondSarnak.Morphic.OAICylinderSieve
import GelfondSarnak.Morphic.OAIOmega

/-!
# Applying the truncation after conditioning: OAI Section 15.2 (first part)

OAI, Section 15.2: "Condition on `n_F` with `R_d = 1`. At every `n + b_j`, take the primitive
forbidden specifications compatible with these fixed residues. Omit their fixed-coordinate tests,
leaving exact cylinders on the coordinates `S ∖ F`. Each has width at most `LJ + 1`. There is no
whole-space event ... Avoiding these residual events is exactly the condition `n + b_j ∈ Y` for
every `j`."

Setting: a closed line with signs `ε : Fin n → Bool` and labels `e : Fin n → D`, offsets
`b = pathOff h (extSgn ε) (extLab e)`, fixed primes `F = fixedSet B n (extLab e)`, and fixed
residues `x : Ω = OmegaB B`. A free point `y : Ω` gives the integer `liftΩ B (mergeΩ F x y)`, whose
residues are those of `x` on `F` and of `y` elsewhere.

* `residSet h B F x σ c`: the set of free points `y` at which `σ` qualifies at
  `liftΩ B (mergeΩ F x y) + c`; `residS B F σ`: the coordinates of `Π(σ) ∖ F`.
* `residSet_exact`: a residual set is empty or the exact cylinder on `residS B F σ` ("omit their
  fixed-coordinate tests, leaving exact cylinders on the coordinates `S ∖ F`").
* `residFam h B D n ε e x`: the nonempty residual sets of the valid primitive specifications at
  the line vertices `n + b_j`, `j ≤ n`.
* `residFam_exact`: under `NoFixedQual` (no fixed-supported primitive specification qualifies at
  a tree vertex) the family is exact, i.e. its supports are nonempty ("there is no whole-space
  event"); `residFam_width`: the width bound `LJ + 1`.
* `mem_residFam_iff`, `prod_oaiY_indicator_eq`: "avoiding these residual events is exactly the
  condition `n + b_j ∈ Y` for every `j`".
* `resid_sieve_pointwise`: Lemma 15.1 (`ExactFamily.truncation`) applied pointwise in `y`, with
  `w = LJ + 1`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### Residues of lifts -/

/-- Two lifts agree modulo a prime of `S` iff the points agree at that coordinate. -/
theorem resid_dvd_lift_sub_iff {B : ℝ} (u v : OmegaB B) (p : bandSet B) :
    ((p : ℕ) : ℤ) ∣ liftΩ B u - liftΩ B v ↔ u p = v p := by
  have hu := congrFun (resVec_liftΩ B u) p
  have hv := congrFun (resVec_liftΩ B v) p
  simp only [resVec] at hu hv
  rw [← resFin_eq_iff (p : ℕ) (bandSet_coe_pos p), hu, hv]

/-- Every coordinate of `Ω` takes at least two values. -/
theorem resid_two (B : ℝ) : ∀ p : bandSet B, ∃ b c : Fin (p : ℕ), b ≠ c := by
  intro p
  have h2 := (bandSet_prime p.2).two_le
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro h
  have := congrArg Fin.val h
  simp at this

/-! ### Residual sets of one specification -/

/-- The free points `y` at which `σ` qualifies at `liftΩ B (mergeΩ F x y) + c`. -/
def residSet (h : ℕ) (B : ℝ) (F : Finset ℕ) (x : OmegaB B) (σ : PathSpec) (c : ℤ) :
    Finset (OmegaB B) :=
  Finset.univ.filter fun y => σ.Qual h (liftΩ B (mergeΩ F x y) + c)

/-- The coordinates of `Π(σ) ∖ F`. -/
def residS (B : ℝ) (F : Finset ℕ) (σ : PathSpec) : Finset (bandSet B) :=
  Finset.univ.filter fun p => (p : ℕ) ∈ σ.supp \ F

theorem mem_residSet {h : ℕ} {B : ℝ} {F : Finset ℕ} {x : OmegaB B} {σ : PathSpec} {c : ℤ}
    {y : OmegaB B} : y ∈ residSet h B F x σ c ↔ σ.Qual h (liftΩ B (mergeΩ F x y) + c) := by
  simp [residSet]

theorem mem_residS {B : ℝ} {F : Finset ℕ} {σ : PathSpec} {p : bandSet B} :
    p ∈ residS B F σ ↔ (p : ℕ) ∈ σ.supp ∧ (p : ℕ) ∉ F := by
  simp [residS]

/-- "Omit their fixed-coordinate tests, leaving exact cylinders on the coordinates `S ∖ F`": a
residual set is empty or the exact cylinder on `Π(σ) ∖ F`. -/
theorem residSet_exact (h : ℕ) {B : ℝ} (F : Finset ℕ) (x : OmegaB B) (σ : PathSpec) (c : ℤ)
    (hsqσ : ∀ i < σ.m, Squarefree (σ.lab i)) (hsupp : σ.supp ⊆ bandSet B) :
    residSet h B F x σ c = ∅ ∨ ∃ a : OmegaB B, residSet h B F x σ c = ecyl (residS B F σ) a := by
  rcases (residSet h B F x σ c).eq_empty_or_nonempty with hE | ⟨y₀, hy₀⟩
  · exact Or.inl hE
  refine Or.inr ⟨y₀, ?_⟩
  have hQ₀ : σ.Qual h (liftΩ B (mergeΩ F x y₀) + c) := mem_residSet.1 hy₀
  ext y
  rw [mem_ecyl, mem_residSet]
  constructor
  · intro hQ p hp
    obtain ⟨hpS, hpF⟩ := mem_residS.1 hp
    have h1 := PathSpec.qual_dvd_sub h σ hQ hQ₀ hpS
    rw [show liftΩ B (mergeΩ F x y) + c - (liftΩ B (mergeΩ F x y₀) + c) =
      liftΩ B (mergeΩ F x y) - liftΩ B (mergeΩ F x y₀) by ring] at h1
    have h2 := (resid_dvd_lift_sub_iff _ _ p).1 h1
    rwa [mergeΩ_agree_compl F x y p hpF, mergeΩ_agree_compl F x y₀ p hpF] at h2
  · intro hy
    refine (qual_congr h σ hsqσ (fun q hq => ?_) c).1 hQ₀
    refine (resid_dvd_lift_sub_iff _ _ ⟨q, hsupp hq⟩).2 ?_
    by_cases hqF : q ∈ F
    · rw [mergeΩ_agree F x y ⟨q, hsupp hq⟩ hqF, mergeΩ_agree F x y₀ ⟨q, hsupp hq⟩ hqF]
    · rw [mergeΩ_agree_compl F x y ⟨q, hsupp hq⟩ hqF,
        mergeΩ_agree_compl F x y₀ ⟨q, hsupp hq⟩ hqF]
      exact hy _ (mem_residS.2 ⟨hq, hqF⟩)

/-! ### Valid specifications -/

section Valid

variable {h : ℕ} {B : ℝ} {L : ℕ} {D : Finset ℕ} {σ : PathSpec}

theorem resid_supp_subset (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hV : σ.Valid h B L D) : σ.supp ⊆ bandSet B := by
  intro q hq
  unfold PathSpec.supp at hq
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact hV.2.2.2.2.1
  · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq
    exact hband _ (hV.2.2.1 i (Finset.mem_range.1 hi)) hqi

theorem resid_sq (hsq : ∀ d ∈ D, Squarefree d) (hV : σ.Valid h B L D) :
    ∀ i < σ.m, Squarefree (σ.lab i) := fun i hi => hsq _ (hV.2.2.1 i hi)

/-- `|Π(σ)| ≤ mJ + 1`. -/
theorem resid_card_supp_le {J : ℕ} (hJ : ∀ d ∈ D, d.primeFactors.card ≤ J)
    (hV : σ.Valid h B L D) : σ.supp.card ≤ σ.m * J + 1 := by
  unfold PathSpec.supp
  refine (Finset.card_insert_le _ _).trans ?_
  have : ((Finset.range σ.m).biUnion fun i => (σ.lab i).primeFactors).card ≤ σ.m * J := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i ∈ Finset.range σ.m, (σ.lab i).primeFactors.card
        ≤ ∑ _i ∈ Finset.range σ.m, J :=
          Finset.sum_le_sum fun i hi => hJ _ (hV.2.2.1 i (Finset.mem_range.1 hi))
      _ = σ.m * J := by simp
  omega

theorem resid_card_residS_le (F : Finset ℕ) : (residS B F σ).card ≤ σ.supp.card := by
  refine Finset.card_le_card_of_injOn (fun p : bandSet B => (p : ℕ)) (fun p hp => ?_)
    (fun p _ q _ hpq => Subtype.ext hpq)
  exact (mem_residS.1 (Finset.mem_coe.1 hp)).1

end Valid

/-! ### The residual family of a line -/

section Family

variable {h : ℕ} {B : ℝ} {D : Finset ℕ} {n : ℕ} {ε : Fin n → Bool} {e : Fin n → D}
  {x : OmegaB B}

/-- The residual events of a line: the nonempty residual sets, at the vertices `n + b_j`
(`j ≤ n`), of the valid primitive specifications. -/
def residFam (h : ℕ) (B : ℝ) (D : Finset ℕ) (n : ℕ) (ε : Fin n → Bool) (e : Fin n → D)
    (x : OmegaB B) : Finset (Finset (OmegaB B)) :=
  Finset.univ.filter fun E => E.Nonempty ∧ ∃ j ≤ n, ∃ σ : PathSpec,
    σ.Valid h B (oaiSpecLen B) D ∧ σ.Primitive h B (oaiSpecLen B) D ∧
      E = residSet h B (fixedSet B n (extLab e)) x σ (pathOff h (extSgn ε) (extLab e) j)

theorem mem_residFam {E : Finset (OmegaB B)} :
    E ∈ residFam h B D n ε e x ↔ E.Nonempty ∧ ∃ j ≤ n, ∃ σ : PathSpec,
      σ.Valid h B (oaiSpecLen B) D ∧ σ.Primitive h B (oaiSpecLen B) D ∧
        E = residSet h B (fixedSet B n (extLab e)) x σ (pathOff h (extSgn ε) (extLab e) j) := by
  simp [residFam]

/-- A member of the residual family is the exact cylinder on `Π(σ) ∖ F`. -/
theorem residFam_eq_ecyl (hsq : ∀ d ∈ D, Squarefree d)
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) {E : Finset (OmegaB B)}
    (hE : E ∈ residFam h B D n ε e x) :
    ∃ σ : PathSpec, σ.Valid h B (oaiSpecLen B) D ∧ σ.Primitive h B (oaiSpecLen B) D ∧
      ∃ j ≤ n, E = residSet h B (fixedSet B n (extLab e)) x σ (pathOff h (extSgn ε) (extLab e) j) ∧
        ∃ a : OmegaB B, E = ecyl (residS B (fixedSet B n (extLab e)) σ) a := by
  obtain ⟨hne, j, hj, σ, hV, hP, rfl⟩ := mem_residFam.1 hE
  refine ⟨σ, hV, hP, j, hj, rfl, ?_⟩
  rcases residSet_exact h _ x σ _ (resid_sq hsq hV) (resid_supp_subset hband hV) with h0 | h1
  · rw [h0] at hne; exact absurd hne Finset.not_nonempty_empty
  · exact h1

/-- "There is no whole-space event": under `NoFixedQual` the residual family is exact. -/
theorem residFam_exact (hsq : ∀ d ∈ D, Squarefree d)
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hNFQ : NoFixedQual h B D ε e (liftΩ B x)) : ExactFamily (residFam h B D n ε e x) where
  two := resid_two B
  exact := by
    intro E hE
    obtain ⟨σ, hV, hP, j, hj, hEσ, a, hEa⟩ := residFam_eq_ecyl hsq hband hE
    refine ⟨_, a, ?_, hEa⟩
    set F := fixedSet B n (extLab e) with hF
    set b := pathOff h (extSgn ε) (extLab e) with hb
    have hsupp := resid_supp_subset hband hV
    by_contra hS
    -- the support of `σ` lies in `F`
    have hsF : σ.supp ⊆ F := by
      intro q hq
      by_contra hqF
      exact hS ⟨⟨q, hsupp hq⟩, mem_residS.2 ⟨hq, hqF⟩⟩
    -- so `σ` qualifies at `liftΩ B x + b j`
    obtain ⟨y, hy⟩ := (mem_residFam.1 hE).1
    rw [hEσ, mem_residSet] at hy
    have hQ : σ.Qual h (liftΩ B x + b j) := by
      refine (qual_congr h σ (resid_sq hsq hV) (fun q hq => ?_) (b j)).1 hy
      exact (resid_dvd_lift_sub_iff _ _ ⟨q, hsupp hq⟩).2
        (mergeΩ_agree F x y ⟨q, hsupp hq⟩ (hsF hq)).symm
    -- and `b j` is the offset of the tree vertex `firstVisit b j`
    have hmem : firstVisit b j ∈ (lineTree n b).V :=
      mem_lineTree_V.2 ⟨(firstVisit_le b j).trans hj, firstVisit_firstVisit b j⟩
    have := hNFQ σ hV hP hsF (firstVisit b j) hmem
    have hfv : pathOff h (extSgn ε) (extLab e) (firstVisit b j) = b j := firstVisit_spec b j
    rw [hfv] at this
    exact this hQ

/-- "Each has width at most `LJ + 1`." -/
theorem residFam_width {J : ℕ} (hsq : ∀ d ∈ D, Squarefree d)
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (hJ : ∀ d ∈ D, d.primeFactors.card ≤ J) :
    ∀ E ∈ residFam h B D n ε e x, (dsupp E).card ≤ oaiSpecLen B * J + 1 := by
  intro E hE
  obtain ⟨σ, hV, -, j, -, -, a, hEa⟩ := residFam_eq_ecyl hsq hband hE
  rw [hEa, dsupp_ecyl (resid_two B)]
  refine (resid_card_residS_le _).trans ((resid_card_supp_le hJ hV).trans ?_)
  have := Nat.mul_le_mul_right J hV.2.1
  omega

/-- "Avoiding these residual events is exactly the condition `n + b_j ∈ Y` for every `j`." -/
theorem mem_residFam_iff (y : OmegaB B) :
    (∃ E ∈ residFam h B D n ε e x, y ∈ E) ↔
      ∃ j ≤ n, liftΩ B (mergeΩ (fixedSet B n (extLab e)) x y) +
        pathOff h (extSgn ε) (extLab e) j ∉ oaiY B h D := by
  constructor
  · rintro ⟨E, hE, hyE⟩
    obtain ⟨-, j, hj, σ, hV, hP, rfl⟩ := mem_residFam.1 hE
    exact ⟨j, hj, fun hY => hY σ hV hP (mem_residSet.1 hyE)⟩
  · rintro ⟨j, hj, hY⟩
    simp only [oaiY, Set.mem_ofPred_eq] at hY
    push Not at hY
    obtain ⟨σ, hV, hP, hQ⟩ := hY
    have hy : y ∈ residSet h B (fixedSet B n (extLab e)) x σ
        (pathOff h (extSgn ε) (extLab e) j) := mem_residSet.2 hQ
    exact ⟨_, mem_residFam.2 ⟨⟨y, hy⟩, j, hj, σ, hV, hP, rfl⟩, hy⟩

end Family

/-! ### Products of indicators -/

/-- A product of indicators of a set is the indicator that no factor leaves it. -/
theorem resid_prod_indicator_eq (Y : Set ℤ) (n : ℕ) (g : ℕ → ℤ) :
    ∏ j ∈ Finset.range (n + 1), Y.indicator (fun _ => (1 : ℝ)) (g j) =
      if ∃ j ≤ n, g j ∉ Y then 0 else 1 := by
  by_cases hc : ∃ j ≤ n, g j ∉ Y
  · rw [ite_eq_left hc]
    obtain ⟨j, hj, hjY⟩ := hc
    exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      (Set.indicator_of_notMem hjY _)
  · rw [ite_eq_right hc]
    push Not at hc
    refine Finset.prod_eq_one fun j hj => ?_
    exact Set.indicator_of_mem (hc j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))) _

/-- The product `∏_{j ≤ n} 1_Y(z + b_j)` is the indicator that no `z + b_j` leaves `Y`. -/
theorem prod_oaiY_indicator_eq (B : ℝ) (h : ℕ) (D : Finset ℕ) (n : ℕ) (z : ℤ) (b : ℕ → ℤ) :
    ∏ j ∈ Finset.range (n + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ)) (z + b j) =
      if ∃ j ≤ n, z + b j ∉ oaiY B h D then 0 else 1 :=
  resid_prod_indicator_eq (oaiY B h D) n (fun j => z + b j)

/-! ### The truncation, pointwise -/

section Main

variable {h : ℕ} {B : ℝ} {D : Finset ℕ} {n : ℕ} {ε : Fin n → Bool} {e : Fin n → D}
  {x : OmegaB B}

/-- The product of the line indicators is the indicator of avoiding the residual events. -/
theorem resid_prod_eq_ite (y : OmegaB B) :
    ∏ j ∈ Finset.range (n + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
        (liftΩ B (mergeΩ (fixedSet B n (extLab e)) x y) + pathOff h (extSgn ε) (extLab e) j) =
      if ∃ E ∈ residFam h B D n ε e x, y ∈ E then 0 else 1 := by
  rw [prod_oaiY_indicator_eq]
  by_cases hc : ∃ E ∈ residFam h B D n ε e x, y ∈ E
  · rw [ite_eq_left hc, ite_eq_left ((mem_residFam_iff y).1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt (mem_residFam_iff y).2 hc)]

/-- OAI Section 15.2: after conditioning on the fixed residues `x`, Lemma 15.1 applies pointwise
to the residual family, with width `w = LJ + 1`:
`|∏_{j ≤ n} 1_Y(n + b_j) − ∑_{I ∈ P, rk(I) < t} μ(0̂, I) 1_I(y)| ≤ C_M #{J ∈ H_t : y ∈ J}`,
`M = t(LJ + 1)`, `C_M = 2^M (2^M M!)`. -/
theorem resid_sieve_pointwise {J : ℕ} (hsq : ∀ d ∈ D, Squarefree d)
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (hJ : ∀ d ∈ D, d.primeFactors.card ≤ J)
    (hNFQ : NoFixedQual h B D ε e (liftΩ B x)) (t : ℕ) (y : OmegaB B) :
    |(∏ j ∈ Finset.range (n + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
          (liftΩ B (mergeΩ (fixedSet B n (extLab e)) x y) + pathOff h (extSgn ε) (extLab e) j)) -
        ∑ I ∈ (interPoset (residFam h B D n ε e x)).filter
            (fun I => cylRank (residFam h B D n ε e x) I < t ∧ y ∈ I),
          (cylMu (residFam h B D n ε e x) I : ℝ)| ≤
      (2 ^ (t * (oaiSpecLen B * J + 1)) * (2 ^ (t * (oaiSpecLen B * J + 1)) *
          ((t * (oaiSpecLen B * J + 1)).factorial : ℝ))) *
        (((highRank (residFam h B D n ε e x) t).filter fun K => y ∈ K).card : ℝ) := by
  have H := (residFam_exact hsq hband hNFQ).truncation (residFam_width hsq hband hJ) t y
  have H' := (Int.cast_le (R := ℝ)).2 H
  push_cast at H'
  rw [resid_prod_eq_ite]
  convert H' using 4 <;> ext <;> simp only [Finset.mem_filter]

end Main

end

end GelfondSarnak.Morphic
