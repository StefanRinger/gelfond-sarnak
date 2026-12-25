import GelfondSarnak.Pisot.Trials

/-!
# Grid counts for boundary sets (Appendix E, Lemma `d:low-boundary`, counting part)

The grid majorant of `Fejer.lean` needs the number of grid points near the discontinuities of
the table function. The discontinuities are the boundaries of the marker boxes and the digit cuts
of the remainder, which is affine in the coordinates with coefficient `−β^{J₀}D₀` at the
coordinate `k = 0`. Both reduce to one count: at most `(D + 5)(2δG + 1)` of the points `Dg/G`,
`g < G`, lie within `δ` of `p` modulo `1` (`card_near_scaled_le`); annuli
`|dZ(Dg/G − p) − ε| < δ` (`card_annulus_le`); and a fibre count over one coordinate
(`card_filter_le_fiber`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

theorem abs_sub_round_le_of_near {x : ℝ} {δ : ℝ} (h : dZ x < δ) : |x - round x| < δ := h

/-- At most `(D + 5)(2δG + 1)` of the points `Dg/G`, `g < G`, lie within `δ` of `p` modulo `1`. -/
theorem card_near_scaled_le {G D : ℕ} (hG : 0 < G) (hD : 0 < D) (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (((univ : Finset (Fin G)).filter
      fun g : Fin G => dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - p) < δ).card : ℝ) ≤
      (D + 5) * (2 * δ * G + 1) := by
  classical
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set nf : Fin G → ℤ := fun g => round ((D : ℝ) * ((g : ℕ) : ℝ) / G - p) with hnf
  set ff : Fin G → ℤ := fun g => (D : ℤ) * ((g : ℕ) : ℤ) - (G : ℤ) * nf g with hff
  set A := Finset.Icc (⌊-p⌋ - 1) (⌈(D : ℝ) - p⌉ + 1) with hA
  set B := Finset.Ioo ⌊(G : ℝ) * (p - δ)⌋ ⌈(G : ℝ) * (p + δ)⌉ with hB
  set F := (univ : Finset (Fin G)).filter
      fun g : Fin G => dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - p) < δ with hF
  have hmaps : ∀ g ∈ F, (nf g, ff g) ∈ A ×ˢ B := by
    intro g hg
    rw [hF, Finset.mem_filter] at hg
    have hσ := hg.2
    unfold dZ at hσ
    rw [abs_lt] at hσ
    have hg0 : (0 : ℝ) ≤ ((g : ℕ) : ℝ) := Nat.cast_nonneg _
    have hg1 : ((g : ℕ) : ℝ) < G := by exact_mod_cast g.isLt
    have hw0 : 0 ≤ (D : ℝ) * ((g : ℕ) : ℝ) / G := by positivity
    have hw1 : (D : ℝ) * ((g : ℕ) : ℝ) / G < D := by
      rw [div_lt_iff₀ hGr]; nlinarith
    have hr := abs_sub_round ((D : ℝ) * ((g : ℕ) : ℝ) / G - p)
    rw [abs_le] at hr
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · rw [hA, Finset.mem_Icc]
      constructor
      · have h1 : ((⌊-p⌋ - 1 : ℤ) : ℝ) < (nf g : ℝ) := by
          push_cast
          have := Int.floor_le (-p)
          simp only [hnf]
          linarith
        exact_mod_cast h1.le
      · have h1 : (nf g : ℝ) < ((⌈(D : ℝ) - p⌉ + 1 : ℤ) : ℝ) := by
          push_cast
          have := Int.le_ceil ((D : ℝ) - p)
          simp only [hnf]
          linarith
        exact_mod_cast h1.le
    · have hfv : (ff g : ℝ) = G * ((D : ℝ) * ((g : ℕ) : ℝ) / G - nf g) := by
        simp only [hff]; push_cast; field_simp
      rw [hB, Finset.mem_Ioo]
      constructor
      · have h1 : ((⌊(G : ℝ) * (p - δ)⌋ : ℤ) : ℝ) < (ff g : ℝ) := by
          refine lt_of_le_of_lt (Int.floor_le _) ?_
          rw [hfv]
          have : p - δ < (D : ℝ) * ((g : ℕ) : ℝ) / G - nf g := by simp only [hnf]; linarith
          exact mul_lt_mul_of_pos_left this hGr
        exact_mod_cast h1
      · have h1 : (ff g : ℝ) < ((⌈(G : ℝ) * (p + δ)⌉ : ℤ) : ℝ) := by
          refine lt_of_lt_of_le ?_ (Int.le_ceil _)
          rw [hfv]
          have : (D : ℝ) * ((g : ℕ) : ℝ) / G - nf g < p + δ := by simp only [hnf]; linarith
          exact mul_lt_mul_of_pos_left this hGr
        exact_mod_cast h1
  have hinj : Set.InjOn (fun g => (nf g, ff g)) (F : Set (Fin G)) := by
    intro g _ g' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [hff, h1] at h2
    have : (D : ℤ) * ((g : ℕ) : ℤ) = (D : ℤ) * ((g' : ℕ) : ℤ) := by linarith
    have := Int.eq_of_mul_eq_mul_left (by exact_mod_cast hD.ne') this
    exact Fin.ext (by exact_mod_cast this)
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product] at hcard
  have hAc : (A.card : ℝ) ≤ D + 5 := by
    rw [hA, Int.card_Icc]
    have h1 := Int.ceil_lt_add_one ((D : ℝ) - p)
    have h2 := Int.floor_le (-p)
    have h3 : ((⌈(D : ℝ) - p⌉ + 1 + 1 - (⌊-p⌋ - 1) : ℤ) : ℝ) ≤ D + 5 := by
      push_cast
      have := Int.lt_floor_add_one (-p)
      linarith
    have h4 : (((⌈(D : ℝ) - p⌉ + 1 + 1 - (⌊-p⌋ - 1)).toNat : ℕ) : ℝ) =
        ((⌈(D : ℝ) - p⌉ + 1 + 1 - (⌊-p⌋ - 1) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg]
      have : ((0 : ℤ) : ℝ) ≤ ((⌈(D : ℝ) - p⌉ + 1 + 1 - (⌊-p⌋ - 1) : ℤ) : ℝ) := by
        push_cast
        have := Int.le_ceil ((D : ℝ) - p)
        linarith
      exact_mod_cast this
    rw [h4]; exact h3
  have hBc : (B.card : ℝ) ≤ 2 * δ * G + 1 := by
    rw [hB, Int.card_Ioo]
    have h1 := Int.ceil_lt_add_one ((G : ℝ) * (p + δ))
    have h2 := Int.lt_floor_add_one ((G : ℝ) * (p - δ))
    rcases le_or_gt (⌈(G : ℝ) * (p + δ)⌉ - ⌊(G : ℝ) * (p - δ)⌋ - 1) 0 with hneg | hpos
    · rw [Int.toNat_of_nonpos hneg]; simp only [Nat.cast_zero]; positivity
    · have h4 : (((⌈(G : ℝ) * (p + δ)⌉ - ⌊(G : ℝ) * (p - δ)⌋ - 1).toNat : ℕ) : ℝ) =
          ((⌈(G : ℝ) * (p + δ)⌉ - ⌊(G : ℝ) * (p - δ)⌋ - 1 : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
      rw [h4]
      push_cast
      nlinarith
  have : (F.card : ℝ) ≤ (A.card : ℝ) * B.card := by exact_mod_cast hcard
  calc (F.card : ℝ) ≤ (A.card : ℝ) * B.card := this
    _ ≤ (D + 5) * (2 * δ * G + 1) :=
        mul_le_mul hAc hBc (Nat.cast_nonneg _) (by positivity)

theorem dZ_natMul_le (D : ℕ) (u : ℝ) : dZ ((D : ℝ) * u) ≤ D * dZ u := by
  have h := dZ_le ((D : ℝ) * u) ((D : ℤ) * round u)
  push_cast at h
  rw [show (D : ℝ) * u - D * (round u : ℝ) = D * (u - round u) by ring, abs_mul,
    Nat.abs_cast] at h
  exact h

theorem abs_dZ_sub_dZ_le (a b : ℝ) : |dZ a - dZ b| ≤ dZ (a - b) := by
  rw [abs_le]
  have h1 := dZ_add_le (a - b) b
  have h2 := dZ_add_le (b - a) a
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel, dZ_sub_comm] at h2
  constructor <;> linarith

/-- Annuli: at most `2(D + 5)(2δG + 1)` of the points `Dg/G` satisfy `|dZ(Dg/G − p) − ε| < δ`. -/
theorem card_annulus_le {G D : ℕ} (hG : 0 < G) (hD : 0 < D) (p ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (((univ : Finset (Fin G)).filter
      fun g : Fin G => |dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - p) - ε| < δ).card : ℝ) ≤
      2 * ((D + 5) * (2 * δ * G + 1)) := by
  classical
  have hsub : ((univ : Finset (Fin G)).filter
      fun g : Fin G => |dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - p) - ε| < δ) ⊆
      ((univ : Finset (Fin G)).filter
        fun g : Fin G => dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - (p + ε)) < δ) ∪
      ((univ : Finset (Fin G)).filter
        fun g : Fin G => dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - (p - ε)) < δ) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    set w := (D : ℝ) * ((g : ℕ) : ℝ) / G - p with hw
    have hσ := hg.2
    unfold dZ at hσ
    rcases le_or_gt 0 (w - round w) with hpos | hneg
    · left
      refine ⟨Finset.mem_univ _, lt_of_le_of_lt (dZ_le _ (round w)) ?_⟩
      rw [abs_of_nonneg hpos] at hσ
      rw [show (D : ℝ) * ((g : ℕ) : ℝ) / G - (p + ε) - (round w : ℝ) = (w - round w) - ε by
        rw [hw]; ring]
      exact hσ
    · right
      refine ⟨Finset.mem_univ _, lt_of_le_of_lt (dZ_le _ (round w)) ?_⟩
      rw [abs_of_neg hneg] at hσ
      rw [show (D : ℝ) * ((g : ℕ) : ℝ) / G - (p - ε) - (round w : ℝ) = -(-(w - round w) - ε) by
        rw [hw]; ring, abs_neg]
      exact hσ
  have h1 := card_near_scaled_le hG hD (p + ε) hδ
  have h2 := card_near_scaled_le hG hD (p - ε) hδ
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have : (((univ : Finset (Fin G)).filter
      fun g : Fin G => |dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - p) - ε| < δ).card : ℝ) ≤
      (((univ : Finset (Fin G)).filter
        fun g : Fin G => dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - (p + ε)) < δ).card : ℝ) +
      (((univ : Finset (Fin G)).filter
        fun g : Fin G => dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - (p - ε)) < δ).card : ℝ) := by
    exact_mod_cast this
  linarith

/-- Fibre count over one coordinate: if every line through the coordinate `x₀` meets the set in
at most `B` points, the set has at most `G^{|X|−1} B` points. -/
theorem card_filter_le_fiber {X : Type} [Fintype X] [DecidableEq X] {G : ℕ} (x₀ : X)
    (P : (X → Fin G) → Prop) [DecidablePred P] {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ c : X → Fin G, (((univ : Finset (Fin G)).filter
      fun g => P (Function.update c x₀ g)).card : ℝ) ≤ B) :
    (((univ : Finset (X → Fin G)).filter P).card : ℝ) ≤ (G : ℝ) ^ (Fintype.card X - 1) * B := by
  classical
  set ρ : (X → Fin G) → ({x // x ≠ x₀} → Fin G) := fun c x => c x with hρ
  have hmaps : ((univ.filter P : Finset (X → Fin G)) : Set (X → Fin G)).MapsTo ρ
      (univ : Finset ({x // x ≠ x₀} → Fin G)) := fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  have hfib : ∀ r : {x // x ≠ x₀} → Fin G,
      (((univ.filter P).filter fun c => ρ c = r).card : ℝ) ≤ B := by
    intro r
    rcases Finset.eq_empty_or_nonempty ((univ.filter P).filter fun c => ρ c = r) with he | ⟨c', hc'⟩
    · rw [he]; simpa using hB0
    · refine le_trans ?_ (hB c')
      have hc'r : ρ c' = r := (Finset.mem_filter.1 hc').2
      have hinj : Set.InjOn (fun c : X → Fin G => c x₀)
          (((univ.filter P).filter fun c => ρ c = r : Finset (X → Fin G)) : Set (X → Fin G)) := by
        intro c hc d hd h
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc hd
        funext x
        by_cases hx : x = x₀
        · subst hx; exact h
        · have h1 := congrFun hc.2 ⟨x, hx⟩
          have h2 := congrFun hd.2 ⟨x, hx⟩
          simp only [hρ] at h1 h2
          rw [h1, h2]
      have hmap : ∀ c ∈ (univ.filter P).filter (fun c => ρ c = r),
          (fun c : X → Fin G => c x₀) c ∈ (univ : Finset (Fin G)).filter
            fun g => P (Function.update c' x₀ g) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        have : Function.update c' x₀ (c x₀) = c := by
          funext x
          by_cases hx : x = x₀
          · subst hx; simp
          · rw [Function.update_of_ne hx]
            have h1 := congrFun hc.2 ⟨x, hx⟩
            have h2 := congrFun hc'r ⟨x, hx⟩
            simp only [hρ] at h1 h2
            rw [h1, h2]
        rw [this]; exact hc.1
      exact_mod_cast Finset.card_le_card_of_injOn _ hmap hinj
  calc ∑ r : {x // x ≠ x₀} → Fin G, (((univ.filter P).filter fun c => ρ c = r).card : ℝ)
      ≤ ∑ _r : {x // x ≠ x₀} → Fin G, B := Finset.sum_le_sum fun r _ => hfib r
    _ = (G : ℝ) ^ (Fintype.card X - 1) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        push_cast; ring

end

end GelfondSarnak.Pisot
