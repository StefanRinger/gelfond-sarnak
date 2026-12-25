import GelfondSarnak.PisotNumeration.COstRFourier

/-!
# The exact Ostrowski resonance: the indicator of `W_c` is piecewise constant

Paper, Proposition `c:ostrowski-resonance` (proof): "The discontinuities of the indicator
defining `W_c` have `δ`-neighbourhood volume `O(δ)`, uniformly in the shifts. Each relevant
affine map to the circle has fixed bounded slopes."

A finite arc reading `g` (periodic, constant between the points of a finite set `F_b` on
`[0,1)`) composed with an affine map `t ↦ β + ∑_l a_l t_l` with integer slopes is constant off
at most `(|F_b| + 1)(2∑_l|a_l| + 5)` affine hyperplanes of the cube `[0,1)^s`, a bound which
does not depend on the offset `β` (hence not on the shifts `b_j`). The indicator of a
conjunction of such conditions is constant off the union of the hyperplanes. Its Haar average is
the volume of the corresponding subset of the cube.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset MeasureTheory

/-- A `1`-periodic function is `ℤ`-periodic. -/
theorem costr_per_int {g : ℝ → ℤ} (hper : ∀ x, g (x + 1) = g x) (x : ℝ) (k : ℤ) :
    g (x + k) = g x := by
  have hnat : ∀ (n : ℕ) (y : ℝ), g (y + n) = g y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih => intro y; rw [Nat.cast_succ, ← add_assoc, hper, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · push_cast; exact hnat n x
  · have := hnat n (x + ((-n : ℤ) : ℝ))
    push_cast at this ⊢
    rw [neg_add_cancel_right] at this
    exact this.symm

/-- Two points `y ≤ y'` with the same sign pattern against the integer `⌊y⌋ + 1` and the shifted
break points `b + ⌊y⌋` have the same reading. -/
theorem costr_arc_two {g : ℝ → ℤ} (hper : ∀ x, g (x + 1) = g x) (Fb : Finset ℝ)
    (hFb : ∀ x y, 0 ≤ x → x ≤ y → y < 1 → (∀ b ∈ Fb, ¬ (x < b ∧ b ≤ y)) → g x = g y)
    (Th : Set ℝ) {y y' : ℝ} (hyy : y ≤ y') (h1 : ((⌊y⌋ + 1 : ℤ) : ℝ) ∈ Th)
    (h2 : ∀ b ∈ Fb, b + (⌊y⌋ : ℝ) ∈ Th)
    (hsign : ∀ t ∈ Th, SignType.sign (y - t) = SignType.sign (y' - t)) : g y = g y' := by
  set k := ⌊y⌋ with hk
  have hylt : y < ((k + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one y
  have hy' : y' < ((k + 1 : ℤ) : ℝ) := by
    have hs := hsign _ h1
    rw [sign_neg (by linarith)] at hs
    exact sub_neg.1 (sign_eq_neg_one_iff.1 hs.symm)
  have hkle : (k : ℝ) ≤ y := Int.floor_le y
  have hmain : g (y - k) = g (y' - k) := by
    refine hFb (y - k) (y' - k) (by linarith) (by linarith) (by push_cast at hy'; linarith)
      fun b hb ⟨hb1, hb2⟩ => ?_
    have hs := hsign _ (h2 b hb)
    rw [sign_neg (by linarith)] at hs
    have := sub_neg.1 (sign_eq_neg_one_iff.1 hs.symm)
    linarith
  have e1 : g y = g (y - k) := by
    have := costr_per_int hper (y - k) k
    rw [sub_add_cancel] at this; exact this
  have e2 : g y' = g (y' - k) := by
    have := costr_per_int hper (y' - k) k
    rw [sub_add_cancel] at this; exact this
  rw [e1, e2, hmain]

/-- Paper: c:ostrowski-resonance (proof). A finite arc reading composed with an affine map
with integer slopes is constant off at most `(|F_b| + 1)(2W + 5)` hyperplanes of the cube,
`W = ∑_l |a_l|`, whatever the offset `β`. -/
theorem costr_arc_affine {g : ℝ → ℤ} (hper : ∀ x, g (x + 1) = g x) (Fb : Finset ℝ)
    (hFb : ∀ x y, 0 ≤ x → x ≤ y → y < 1 → (∀ b ∈ Fb, ¬ (x < b ∧ b ≤ y)) → g x = g y)
    {s : ℕ} (a : Fin s → ℤ) (β : ℝ) :
    ∃ F : Finset ((Fin s → ℝ) × ℝ),
      (F.card : ℝ) ≤ ((Fb.card : ℝ) + 1) * (2 * ((∑ l, (a l).natAbs : ℕ) : ℝ) + 5) ∧
      (∀ p ∈ F, p.1 ≠ 0) ∧
      ∀ t ∈ cTermCube (Fin s), ∀ t' ∈ cTermCube (Fin s),
        (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
          SignType.sign (∑ k, p.1 k * t' k + p.2)) →
        g (β + ∑ l, (a l : ℝ) * t l) = g (β + ∑ l, (a l : ℝ) * t' l) := by
  classical
  by_cases ha : a = 0
  · refine ⟨∅, by simp; positivity, by simp, fun t _ t' _ _ => ?_⟩
    simp [ha]
  set W : ℕ := ∑ l, (a l).natAbs with hWdef
  set K : Finset ℤ := Icc (⌊β⌋ - W - 2) (⌊β⌋ + W + 2) with hK
  set Th : Finset ℝ := ((insert (0 : ℝ) Fb) ×ˢ K).image (fun bk => bk.1 + (bk.2 : ℝ)) with hTh
  set F : Finset ((Fin s → ℝ) × ℝ) := Th.image (fun t => ((fun l => (a l : ℝ)), β - t)) with hF
  have hKcard : (K.card : ℝ) = 2 * (W : ℝ) + 5 := by
    rw [hK, Int.card_Icc]
    have : ⌊β⌋ + W + 2 + 1 - (⌊β⌋ - W - 2) = ((2 * W + 5 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring
  refine ⟨F, ?_, ?_, ?_⟩
  · have h1 : F.card ≤ Th.card := card_image_le
    have h2 : Th.card ≤ ((insert (0 : ℝ) Fb) ×ˢ K).card := card_image_le
    have h3 : (insert (0 : ℝ) Fb).card ≤ Fb.card + 1 := card_insert_le _ _
    rw [card_product] at h2
    have h4 : ((F.card : ℕ) : ℝ) ≤ ((Fb.card + 1 : ℕ) : ℝ) * (K.card : ℝ) := by
      have : F.card ≤ (Fb.card + 1) * K.card :=
        h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
      exact_mod_cast this
    rw [hKcard] at h4; push_cast at h4; exact h4
  · intro p hp
    obtain ⟨t, -, rfl⟩ := mem_image.1 hp
    intro h0
    apply ha
    funext l
    have := congrFun h0 l
    simpa using this
  · intro t ht t' ht' hsgn
    set y := β + ∑ l, (a l : ℝ) * t l with hy
    set y' := β + ∑ l, (a l : ℝ) * t' l with hy'
    have hsign : ∀ t₀ ∈ (Th : Set ℝ), SignType.sign (y - t₀) = SignType.sign (y' - t₀) := by
      intro t₀ ht₀
      have := hsgn _ (mem_image.2 ⟨t₀, ht₀, rfl⟩)
      simp only at this
      rw [show y - t₀ = ∑ k, (a k : ℝ) * t k + (β - t₀) by rw [hy]; ring,
        show y' - t₀ = ∑ k, (a k : ℝ) * t' k + (β - t₀) by rw [hy']; ring]
      exact this
    have hWR : (W : ℝ) = ∑ l, |(a l : ℝ)| := by
      rw [hWdef]; push_cast
      refine sum_congr rfl fun l _ => ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hdev : ∀ u ∈ cTermCube (Fin s), |∑ l, (a l : ℝ) * u l| ≤ W := by
      intro u hu
      rw [hWR]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      have hul := hu l (Set.mem_univ l)
      rw [abs_mul]
      have : |u l| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hul.1, hul.2]
      nlinarith [abs_nonneg (a l : ℝ)]
    have hwin : ∀ v : ℝ, |v - β| ≤ W → ⌊v⌋ ∈ K ∧ ⌊v⌋ + 1 ∈ K := by
      intro v hv
      rw [abs_le] at hv
      have hb1 := Int.floor_le β
      have hb2 := Int.lt_floor_add_one β
      have hv1 := Int.floor_le v
      have hv2 := Int.lt_floor_add_one v
      have l1 : ((⌊β⌋ - W - 2 : ℤ) : ℝ) < ⌊v⌋ := by push_cast; linarith
      have l2 : ((⌊v⌋ : ℤ) : ℝ) < ⌊β⌋ + W + 1 := by linarith
      have l1' : ⌊β⌋ - W - 2 < ⌊v⌋ := by exact_mod_cast l1
      have l2' : ⌊v⌋ < ⌊β⌋ + W + 1 := by exact_mod_cast l2
      rw [hK, mem_Icc, mem_Icc]
      omega
    have hmemI : ∀ v : ℝ, |v - β| ≤ W → ((⌊v⌋ + 1 : ℤ) : ℝ) ∈ (Th : Set ℝ) := by
      intro v hv
      refine mem_coe.2 (mem_image.2 ⟨(0, ⌊v⌋ + 1),
        mem_product.2 ⟨mem_insert_self _ _, (hwin v hv).2⟩, by simp⟩)
    have hmemB : ∀ v : ℝ, |v - β| ≤ W → ∀ b ∈ Fb, b + (⌊v⌋ : ℝ) ∈ (Th : Set ℝ) := by
      intro v hv b hb
      exact mem_coe.2 (mem_image.2 ⟨(b, ⌊v⌋),
        mem_product.2 ⟨mem_insert_of_mem hb, (hwin v hv).1⟩, rfl⟩)
    have hyW : |y - β| ≤ W := by rw [hy, add_sub_cancel_left]; exact hdev t ht
    have hyW' : |y' - β| ≤ W := by rw [hy', add_sub_cancel_left]; exact hdev t' ht'
    rcases le_total y y' with h | h
    · exact costr_arc_two hper Fb hFb _ h (hmemI y hyW) (hmemB y hyW) hsign
    · exact (costr_arc_two hper Fb hFb _ h (hmemI y' hyW') (hmemB y' hyW')
        fun t₀ ht₀ => (hsign t₀ ht₀).symm).symm

open Classical in
/-- The indicator of a conjunction of conditions on finitely many piecewise constant integer
functions is constant off the union of their hyperplanes. -/
theorem costr_piecewise_forall {s : ℕ} (S : Finset ℕ) (φ : ℕ → (Fin s → ℝ) → ℤ)
    (Fj : ℕ → Finset ((Fin s → ℝ) × ℝ)) (hF0 : ∀ j ∈ S, ∀ p ∈ Fj j, p.1 ≠ 0)
    (hφ : ∀ j ∈ S, ∀ t ∈ cTermCube (Fin s), ∀ t' ∈ cTermCube (Fin s),
      (∀ p ∈ Fj j, SignType.sign (∑ k, p.1 k * t k + p.2) =
        SignType.sign (∑ k, p.1 k * t' k + p.2)) → φ j t = φ j t')
    (Pr : ℕ → ℤ → Prop) :
    CTermPiecewise (fun t => if ∀ j ∈ S, Pr j (φ j t) then (1 : ℂ) else 0)
      (∑ j ∈ S, ((Fj j).card : ℝ)) := by
  refine ⟨S.biUnion Fj, ?_, ?_, ?_⟩
  · have := card_biUnion_le (s := S) (t := Fj)
    exact_mod_cast this
  · intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.1 hp
    exact hF0 j hj p hpj
  · intro t ht t' ht' hsgn
    have heq : ∀ j ∈ S, φ j t = φ j t' := fun j hj =>
      hφ j hj t ht t' ht' fun p hp => hsgn p (mem_biUnion.2 ⟨j, hj, hp⟩)
    have hiff : (∀ j ∈ S, Pr j (φ j t)) ↔ (∀ j ∈ S, Pr j (φ j t')) :=
      ⟨fun h j hj => heq j hj ▸ h j hj, fun h j hj => (heq j hj).symm ▸ h j hj⟩
    simp only [hiff]

open Classical in
/-- The Haar average of the indicator of a measurable set is the volume of its part in the
cube. -/
theorem costr_haar_ind {s : ℕ} (E : Set (Fin s → ℝ)) (hE : MeasurableSet E) :
    cTermHaar (fun t => if t ∈ E then (1 : ℂ) else 0) =
      (((volume {x : Fin s → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧ x ∈ E}).toReal : ℝ) : ℂ) := by
  unfold cTermHaar
  have hfun : (fun t => if t ∈ E then (1 : ℂ) else 0) = fun t => ((E.indicator 1 t : ℝ) : ℂ) := by
    funext t
    by_cases h : t ∈ E <;> simp [h]
  rw [hfun, integral_complex_ofReal, integral_indicator_one hE, measureReal_restrict_apply hE,
    measureReal_def]
  congr 3
  ext x
  simp only [cTermCube, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_ofPred_eq]
  exact and_comm

end GelfondSarnak.PisotNumeration
