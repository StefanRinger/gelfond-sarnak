import GelfondSarnak.PisotNumeration.COstCFejer
import Mathlib.Data.Int.Interval

/-!
# Grid counts for arcs and boxes (for c:ostrowski-directions)

Elementary counts of grid points `c/G` relative to arcs `[b, b + ℓ)` of `𝕋`, used to turn the
Fejér visit bound `costc_visits_le` into a two-sided box count:
* `costc_card_fract_lt`: at most `ℓG + 1` grid points lie in an arc of length `ℓ`;
* `costc_card_near_arc`: at most `G(ℓ + 2ρ) + 1` grid points lie within `ρ` of it;
* `costc_abs_prod_sub_prod_le`: `|∏ aᵢ − ∏ bᵢ| ≤ ∑ |aᵢ − bᵢ|` on `[0,1]`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

/-- At most `ℓG + 1` of the points `m/G` lie in an arc of length `ℓ`. -/
theorem costc_card_fract_lt {G : ℕ} (hG : 0 < G) (b ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (((univ : Finset (Fin G)).filter
      (fun m : Fin G => Int.fract (((m : ℕ) : ℝ) / G - b) < ℓ)).card : ℝ) ≤ ℓ * G + 1 := by
  classical
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  set f : Fin G → ℤ := fun m => ((m : ℕ) : ℤ) - G * ⌊((m : ℕ) : ℝ) / G - b⌋ with hf
  set I := Finset.Ico ⌈(G : ℝ) * b⌉ ⌈(G : ℝ) * b + G * ℓ⌉ with hI
  have hfr : ∀ m : Fin G, ((f m : ℤ) : ℝ) = G * (Int.fract (((m : ℕ) : ℝ) / G - b) + b) := by
    intro m
    rw [hf, Int.fract]
    push_cast
    field_simp
    ring
  have hmaps : ∀ m ∈ (univ : Finset (Fin G)).filter
      (fun m : Fin G => Int.fract (((m : ℕ) : ℝ) / G - b) < ℓ), f m ∈ I := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    have h0 := Int.fract_nonneg (((m : ℕ) : ℝ) / G - b)
    rw [hI, Finset.mem_Ico]
    constructor
    · rw [Int.ceil_le, hfr]; nlinarith
    · rw [Int.lt_ceil, hfr]; nlinarith
  have hinj : Set.InjOn f ((univ : Finset (Fin G)).filter
      (fun m : Fin G => Int.fract (((m : ℕ) : ℝ) / G - b) < ℓ) : Set (Fin G)) := by
    intro m _ m' _ hmm
    simp only [hf] at hmm
    have hd : ((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ) =
        G * (⌊((m : ℕ) : ℝ) / G - b⌋ - ⌊((m' : ℕ) : ℝ) / G - b⌋) := by linarith
    have h1 := m.2; have h2 := m'.2
    have hlt : |((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ)| < G := by
      rw [abs_lt]; constructor <;> omega
    rw [hd, abs_mul] at hlt
    have hk : ⌊((m : ℕ) : ℝ) / G - b⌋ - ⌊((m' : ℕ) : ℝ) / G - b⌋ = 0 := by
      by_contra hne
      have : 1 ≤ |⌊((m : ℕ) : ℝ) / G - b⌋ - ⌊((m' : ℕ) : ℝ) / G - b⌋| := Int.one_le_abs hne
      have hG0 : |(G : ℤ)| = G := abs_of_nonneg (by positivity)
      rw [hG0] at hlt
      nlinarith
    rw [hk, mul_zero] at hd
    exact Fin.ext (by omega)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [hI, Int.card_Ico] at hcard
  have hc1 := Int.ceil_lt_add_one ((G : ℝ) * b + G * ℓ)
  have hc2 := Int.le_ceil ((G : ℝ) * b)
  have hle : (((Int.toNat (⌈(G : ℝ) * b + G * ℓ⌉ - ⌈(G : ℝ) * b⌉)) : ℕ) : ℝ) ≤ ℓ * G + 1 := by
    rcases le_or_gt (⌈(G : ℝ) * b + G * ℓ⌉ - ⌈(G : ℝ) * b⌉) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; simp; positivity
    · have : ((Int.toNat (⌈(G : ℝ) * b + G * ℓ⌉ - ⌈(G : ℝ) * b⌉) : ℕ) : ℝ) =
          ((⌈(G : ℝ) * b + G * ℓ⌉ - ⌈(G : ℝ) * b⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
      rw [this]; push_cast; linarith
  exact (Nat.cast_le.2 hcard).trans hle

open Classical in
/-- At most `G(ℓ + 2ρ) + 1` of the points `c/G` lie within `ρ` of an arc of length `ℓ`. -/
theorem costc_card_near_arc {G : ℕ} (hG : 0 < G) (b ℓ : ℝ) (hℓ : 0 ≤ ℓ) {ρ : ℝ} (hρ : 0 < ρ) :
    (((univ : Finset (Fin G)).filter (fun c : Fin G => ∃ e : ℝ, Int.fract (e - b) < ℓ ∧
      dZ (e - ((c : ℕ) : ℝ) / G) < ρ)).card : ℝ) ≤ G * (ℓ + 2 * ρ) + 1 := by
  classical
  rcases le_or_gt 1 (ℓ + 2 * ρ) with h1 | h1
  · have : (((univ : Finset (Fin G)).filter (fun c : Fin G => ∃ e : ℝ, Int.fract (e - b) < ℓ ∧
        dZ (e - ((c : ℕ) : ℝ) / G) < ρ)).card : ℝ) ≤ G := by
      have := Finset.card_filter_le (univ : Finset (Fin G)) (fun c : Fin G => ∃ e : ℝ,
        Int.fract (e - b) < ℓ ∧ dZ (e - ((c : ℕ) : ℝ) / G) < ρ)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hG0 : (0 : ℝ) ≤ G := by positivity
    nlinarith
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_))
      ((costc_card_fract_lt hG (b - ρ) (ℓ + 2 * ρ) (by linarith)).trans (le_of_eq (by ring)))
    intro c hc
    obtain ⟨e, he, hd⟩ := (Finset.mem_filter.1 hc).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    set s := e - ((c : ℕ) : ℝ) / G - round (e - ((c : ℕ) : ℝ) / G) with hs
    have hs' : |s| < ρ := hd
    have hu0 := Int.fract_nonneg (e - b)
    have hfr : Int.fract (((c : ℕ) : ℝ) / G - (b - ρ)) = Int.fract (e - b) + ρ - s := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [(abs_lt.1 hs').2], by linarith [(abs_lt.1 hs').1], ?_⟩
      refine ⟨⌊e - b⌋ - round (e - ((c : ℕ) : ℝ) / G), ?_⟩
      rw [hs, Int.fract]
      push_cast
      ring
    rw [hfr]
    linarith [(abs_lt.1 hs').1]

/-- `|∏ aᵢ − ∏ bᵢ| ≤ ∑ |aᵢ − bᵢ|` for factors in `[0, 1]`. -/
theorem costc_abs_prod_sub_prod_le {X : Type} [DecidableEq X] (s : Finset X) (u w : X → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    |∏ i ∈ s, u i - ∏ i ∈ s, w i| ≤ ∑ i ∈ s, |u i - w i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hU0 : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i _ => hu0 i
    have hW0 : 0 ≤ ∏ i ∈ s, w i := Finset.prod_nonneg fun i _ => hw0 i
    have hW1 : ∏ i ∈ s, w i ≤ 1 := Finset.prod_le_one₀ (fun i _ => hw0 i) fun i _ => hw1 i
    have e : u j * ∏ i ∈ s, u i - w j * ∏ i ∈ s, w i =
        u j * (∏ i ∈ s, u i - ∏ i ∈ s, w i) + (u j - w j) * ∏ i ∈ s, w i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hu0 j), abs_of_nonneg hW0]
    have h1 : u j * |∏ i ∈ s, u i - ∏ i ∈ s, w i| ≤ |∏ i ∈ s, u i - ∏ i ∈ s, w i| := by
      have := abs_nonneg (∏ i ∈ s, u i - ∏ i ∈ s, w i)
      nlinarith [hu1 j]
    have h2 : |u j - w j| * ∏ i ∈ s, w i ≤ |u j - w j| := by
      have := abs_nonneg (u j - w j)
      nlinarith
    linarith

end

end GelfondSarnak.PisotNumeration.COst
