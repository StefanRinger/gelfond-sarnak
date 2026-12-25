import GelfondSarnak.PisotNumeration.CUpTLeafMain
import GelfondSarnak.PisotNumeration.CUpTUnit

/-!
# The items of the conclusion for a leaf system

Paper: c:upper-tree, c:upper-draw-character. Supports of the history (every drawn pair lies
below the range of its leaf), the size of the cube vertices, the conditional draw character of
every direction, and the interface theorem: a leaf system with the leaf hypotheses, the marginal
items and the insertion bound yields `UpperTreeConclusion`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-- A sequential mean vanishes if its integrand vanishes on every history reachable along the
supports of the laws. -/
theorem cupSeqMean_eq_zero {B : ℕ} :
    ∀ (A : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) (F : List (Fin B × Fin B) → ℝ)
      (Good : List (Fin B × Fin B) → Prop), Good [] →
      (∀ pre p p', Good pre → (κ pre).weight p ≠ 0 → (κ pre).weight p' ≠ 0 →
        Good (pre ++ [(p, p')])) →
      (∀ l, Good l → l.length = A → F l = 0) → cupSeqMean A κ F = 0
  | 0, _, F, Good, h0, _, hF => hF [] h0 rfl
  | A + 1, κ, F, Good, h0, hstep, hF => by
    simp only [cupSeqMean]
    have hinner : ∀ p p', (κ []).weight p ≠ 0 → (κ []).weight p' ≠ 0 →
        cupSeqMean A (fun l => κ ((p, p') :: l)) (fun l => F ((p, p') :: l)) = 0 := by
      intro p p' hp hp'
      refine cupSeqMean_eq_zero A _ _ (fun l => Good ((p, p') :: l)) ?_ ?_ ?_
      · have := hstep [] p p' h0 hp hp'; simpa using this
      · intro pre q q' hg hq hq'
        have := hstep ((p, p') :: pre) q q' hg hq hq'
        simpa using this
      · intro l hl hlen; exact hF _ hl (by simp [hlen])
    unfold FiniteLaw.real
    refine Finset.sum_eq_zero (fun p _ => ?_)
    by_cases hp : (κ []).weight p = 0
    · simp [hp]
    · show (κ []).weight p * ∑ i, (κ []).weight i * _ = 0
      rw [Finset.sum_eq_zero (fun p' _ => ?_), mul_zero]
      by_cases hp' : (κ []).weight p' = 0
      · simp [hp']
      · rw [hinner p p' hp hp', mul_zero]

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)

theorem leafFin_spec (k : ℕ) (hk : k < L.AT d₀) :
    L.off d₀ (L.leafFin d₀ k) ≤ k ∧ k < L.off d₀ (L.leafFin d₀ k) + L.na d₀ (L.leafFin d₀ k) := by
  have hK := L.hK
  constructor
  · exact Nat.findGreatest_spec (P := fun e => L.off d₀ e ≤ k) (m := 0) (Nat.zero_le _)
      (by simp [cupTOff])
  · change k < L.off d₀ (L.leafIdx d₀ k + 1)
    by_cases h : L.leafIdx d₀ k + 1 ≤ L.K - 1
    · have := Nat.findGreatest_is_greatest (P := fun e => L.off d₀ e ≤ k)
        (k := L.leafIdx d₀ k + 1) (by unfold leafIdx; omega) h
      simp only [not_le] at this
      exact this
    · have hle := L.leafIdx_lt d₀ k
      have : L.leafIdx d₀ k + 1 = L.K := by omega
      rw [this]; exact hk

/-- Every reachable history is admissible. -/
theorem histLaw_support (bs : L.Base) (pre : List (Fin L.B × Fin L.B))
    (hpre : pre.length < L.AT d₀) (p : Fin L.B) (hp : (L.histLaw d₀ bs pre).weight p ≠ 0) :
    p.val < L.Bl (L.leafFin d₀ pre.length) := by
  unfold histLaw at hp
  simp only at hp
  split_ifs at hp with h
  · obtain ⟨a, _, ha⟩ := map_support _ _ _ hp
    rw [← ha]; simp
  · exact absurd (by have := L.leafFin_spec d₀ _ hpre; omega) h

theorem adm_snoc (pre : List (Fin L.B × Fin L.B)) (hadm : L.Adm d₀ pre) (p p' : Fin L.B)
    (hp : p.val < L.Bl (L.leafFin d₀ pre.length)) (hp' : p'.val < L.Bl (L.leafFin d₀ pre.length)) :
    L.Adm d₀ (pre ++ [(p, p')]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases h : k < pre.length
  · rw [List.getElem_append_left h]; exact hadm k h
  · have hk' : k = pre.length := by omega
    subst hk'
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨hp, hp'⟩

/-- Reachable histories of length at most `A` are admissible. -/
theorem seq_good (bs : L.Base) (pre : List (Fin L.B × Fin L.B)) (p p' : Fin L.B)
    (hg : pre.length ≤ L.AT d₀ → L.Adm d₀ pre) (hp : (L.histLaw d₀ bs pre).weight p ≠ 0)
    (hp' : (L.histLaw d₀ bs pre).weight p' ≠ 0) :
    (pre ++ [(p, p')]).length ≤ L.AT d₀ → L.Adm d₀ (pre ++ [(p, p')]) := by
  intro hlen
  simp only [List.length_append, List.length_singleton] at hlen
  exact L.adm_snoc d₀ pre (hg (by omega)) p p' (L.histLaw_support d₀ bs pre (by omega) p hp)
    (L.histLaw_support d₀ bs pre (by omega) p' hp')

theorem hist_point (xOf : L.Base → ℤ) (ι0 : L.Int) (ω : L.LeafV)
    (pairs : List (Fin L.B × Fin L.B)) (σ : Fin (L.AT d₀) → Bool) :
    (L.hist d₀ xOf).point (ι0, ω) pairs σ = L.pt d₀ L.K ι0 (L.yvals ω) pairs σ := by
  unfold CUpHistory.point
  simp only [hist]
  rw [L.pt_K d₀]
  rfl

/-- Paper: c:upper-tree, item 4: almost surely every cube vertex is bounded, given the bound
on the shifted points. -/
theorem hist_point_bound (xOf : L.Base → ℤ) (N : ℝ)
    (h4 : ∀ ι0, L.intLaw.weight ι0 ≠ 0 → ∀ u : Fin L.K → ℤ,
      (∀ e, 1 - ((L.r e * L.na d₀ e * L.Bl e : ℕ) : ℤ) ≤ u e ∧
        u e ≤ L.Y e + ((L.r e * L.na d₀ e * L.Bl e : ℕ) : ℤ)) →
      |((L.Xint ι0 + ∑ e, L.S ι0 e * u e : ℤ) : ℝ)| ≤ 2 * N ^ 2) :
    (L.hist d₀ xOf).AlmostSurely
      (fun bs pairs => ∀ σ, |((L.hist d₀ xOf).point bs pairs σ : ℝ)| ≤ 2 * N ^ 2) := by
  unfold CUpHistory.AlmostSurely
  erw [L.hist_mean d₀ xOf]
  unfold FiniteLaw.real
  refine Finset.sum_eq_zero (fun ι0 _ => ?_)
  by_cases hι0 : L.intLaw.weight ι0 = 0
  · simp [hι0]
  · simp only []
    rw [Finset.sum_eq_zero (fun ω _ => ?_), mul_zero]
    rw [cupSeqMean_eq_zero (L.AT d₀) _ _ (fun l => l.length ≤ L.AT d₀ → L.Adm d₀ l)
      (fun _ => L.adm_nil d₀) (fun pre p p' hg hp hp' => L.seq_good d₀ _ pre p p' hg hp hp'), mul_zero]
    intro l hl hlen
    have hadm := hl hlen.le
    rw [if_pos]
    intro σ
    rw [L.hist_point d₀ xOf ι0 ω l σ]
    unfold pt
    have := h4 ι0 hι0 (fun e => L.yvals ω e + L.ptShift d₀ L.K l σ e) (fun e => by
      have h1 := L.ptShift_abs_le d₀ L.K l hadm σ e
      have h2 := L.yvals_mem ω e
      rw [abs_le] at h1
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    exact this

/-- The conditional draw character of a law. -/
def CharProp {n dstar : ℕ} (s : ℕ) (Q Cc : ℝ) (αC : Fin dstar → ℝ) (μ : FiniteLaw (Fin n))
    (D : ℤ) : Prop :=
  ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) → ∀ H : Polynomial ℝ,
    H.natDegree ≤ s → H.coeff s = cupRow a' αC * (D : ℝ) ^ s →
      ‖μ.complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ Cc

/-- Paper: c:upper-draw-character, item 6 for the history of a leaf system. -/
theorem hist_character {dstar : ℕ} (xOf : L.Base → ℤ) (s : ℕ) (Q Cc : ℝ)
    (αC : Fin dstar → ℝ)
    (h6 : ∀ (e : Fin L.K) (ι0 : L.Int), L.intLaw.weight ι0 ≠ 0 →
      (∀ b j z, CharProp s Q Cc αC (L.lawOf e b j ι0 z) (L.S ι0 e * L.r e)) ∧
      CharProp s Q Cc αC (L.tlaw e ι0) (L.S ι0 e * L.r e)) :
    ∀ bs, (L.hist d₀ xOf).base.weight bs ≠ 0 → ∀ k : Fin (L.AT d₀),
      ∀ pre : List (Fin L.B × Fin L.B), pre.length = k.val →
      ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ s →
        H.coeff s = cupRow a' αC * ((L.hist d₀ xOf).D bs k : ℝ) ^ s →
        ‖((L.hist d₀ xOf).law bs pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ Cc := by
  intro bs hbs k pre hlen a' ha' ha'b H hH hcoeff
  have hι0 : L.intLaw.weight bs.1 ≠ 0 := by
    intro h0; apply hbs
    change L.intLaw.weight bs.1 * L.leafLaw.weight bs.2 = 0
    rw [h0, zero_mul]
  have hsp := L.leafFin_spec d₀ k.val k.isLt
  set E := L.leafFin d₀ k.val with hE
  have hj : k.val - L.off d₀ E < L.na d₀ E := by omega
  change ‖(L.histLaw d₀ bs pre).complex _‖ ≤ Cc
  rw [L.histLaw_block d₀ bs pre E (k.val - L.off d₀ E) hj (by omega), FiniteLaw.map_complex]
  simp only [Fin.val_castLE]
  have hD : ((L.hist d₀ xOf).D bs k : ℝ) = ((L.S bs.1 E * L.r E : ℤ) : ℝ) := rfl
  rw [hD] at hcoeff
  unfold lawAt
  split
  · exact (h6 E bs.1 hι0).1 _ _ _ a' ha' ha'b H hH hcoeff
  · exact (h6 E bs.1 hι0).2 a' ha' ha'b H hH hcoeff

end CUpTLeaf

end GelfondSarnak.PisotNumeration
