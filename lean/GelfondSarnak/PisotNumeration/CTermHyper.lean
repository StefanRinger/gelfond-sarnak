import GelfondSarnak.PisotNumeration.CTermStatement
import GelfondSarnak.Pisot.LowDigits

/-!
# Affine arrangements, half-open digit cuts and box tests

Paper, Lemma `c:ray-tori` (proof of the hyperplane statement): "the box tests are
hyperplane conditions, the chart remainder is affine in `t` on each box cell, and the first `l`
greedy digits of a remainder in `[0, 1)` change only at `O((⌊β⌋ + 3)^l)` cuts".

* `cterm_piecewise_of_signs`: a function that is determined by the sign pattern of a finite
  family of affine functions is constant off at most as many hyperplanes (constant members are
  dropped);
* `cterm_digit_cuts`: the half-open greedy rule: the first `J` digits of `s ∈ [0, 1)` depend only
  on which of at most `(⌊β⌋₊ + 3)^J` cuts lie below `s`;
* `cterm_box_signs`: the box test `dZ(y) < ε` and the lattice point `round y` of an affine
  function `y` on the cube are determined by the signs of `y − m ∓ 1/2`, `y − m ∓ ε` for the
  `≤ 2⌈∑|w|⌉ + 5` integers `m` of a window.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-- The affine function `t ↦ p.1·t + p.2`. -/
def cTermAff {m : Type} [Fintype m] (p : (m → ℝ) × ℝ) (t : m → ℝ) : ℝ :=
  ∑ k, p.1 k * t k + p.2

theorem cterm_sign_eq_nonneg {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    (0 ≤ x ↔ 0 ≤ y) := by
  rw [← sign_nonneg_iff, h, sign_nonneg_iff]

theorem cterm_sign_eq_neg {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    (x < 0 ↔ y < 0) := by
  have := cterm_sign_eq_nonneg h
  constructor
  · intro hx; by_contra hy; push Not at hy; linarith [this.2 hy]
  · intro hy; by_contra hx; push Not at hx; linarith [this.1 hx]

theorem cterm_sign_eq_pos {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    (0 < x ↔ 0 < y) := by
  have h1 := cterm_sign_eq_nonneg h
  have h2 : x = 0 ↔ y = 0 := by rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  constructor
  · intro hx; exact lt_of_le_of_ne (h1.1 hx.le) (fun e => hx.ne' (h2.2 e.symm))
  · intro hy; exact lt_of_le_of_ne (h1.2 hy.le) (fun e => hy.ne' (h2.1 e.symm))

/-- Paper: c:ray-tori (proof). A function determined by the signs of a finite family of affine
functions on the cube is constant off at most `#F` hyperplanes. -/
theorem cterm_piecewise_of_signs {m : Type} [Fintype m] (f : (m → ℝ) → ℂ)
    (F : Finset ((m → ℝ) × ℝ)) (N : ℝ) (hN : (F.card : ℝ) ≤ N)
    (h : ∀ t ∈ cTermCube m, ∀ t' ∈ cTermCube m,
      (∀ p ∈ F, SignType.sign (cTermAff p t) = SignType.sign (cTermAff p t')) → f t = f t') :
    CTermPiecewise f N := by
  classical
  refine ⟨F.filter fun p => p.1 ≠ 0, ?_, fun p hp => (Finset.mem_filter.1 hp).2,
    fun t ht t' ht' hs => h t ht t' ht' fun p hp => ?_⟩
  · exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) hN
  · by_cases hp0 : p.1 = 0
    · simp [cTermAff, hp0]
    · exact hs p (Finset.mem_filter.2 ⟨hp, hp0⟩)

/-! ### Half-open digit cuts -/

/-- The cut set at depth `J`. -/
def cTermCuts (β : ℝ) : ℕ → Finset ℝ
  | 0 => ∅
  | J + 1 => (range (⌊β⌋₊ + 2)).image (fun j : ℕ => (j : ℝ) / β) ∪
      (cTermCuts β J ×ˢ range (⌊β⌋₊ + 1)).image (fun p : ℝ × ℕ => (p.1 + p.2) / β)

theorem cterm_cuts_card (β : ℝ) (J : ℕ) : (cTermCuts β J).card + 1 ≤ (⌊β⌋₊ + 3) ^ J := by
  induction J with
  | zero => simp [cTermCuts]
  | succ J ih =>
    simp only [cTermCuts]
    have h1 := Finset.card_union_le ((range (⌊β⌋₊ + 2)).image (fun j : ℕ => (j : ℝ) / β))
      ((cTermCuts β J ×ˢ range (⌊β⌋₊ + 1)).image (fun p : ℝ × ℕ => (p.1 + p.2) / β))
    have h2 := Finset.card_image_le (s := range (⌊β⌋₊ + 2)) (f := fun j : ℕ => (j : ℝ) / β)
    have h3 := Finset.card_image_le (s := cTermCuts β J ×ˢ range (⌊β⌋₊ + 1))
      (f := fun p : ℝ × ℕ => (p.1 + p.2) / β)
    rw [Finset.card_product, card_range] at h3
    rw [card_range] at h2
    rw [pow_succ]
    nlinarith

theorem cterm_floor_eq (hβ : 1 < β) {s s' : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (hs' : 0 ≤ s')
    (hs'1 : s' < 1) (hc : ∀ j : ℕ, j < ⌊β⌋₊ + 2 → ((j : ℝ) / β ≤ s ↔ (j : ℝ) / β ≤ s')) :
    ⌊β * s⌋₊ = ⌊β * s'⌋₊ := by
  have hβ0 : 0 < β := by linarith
  have key : ∀ a b : ℝ, 0 ≤ a → a < 1 → 0 ≤ b →
      (∀ j : ℕ, j < ⌊β⌋₊ + 2 → ((j : ℝ) / β ≤ a → (j : ℝ) / β ≤ b)) → ⌊β * a⌋₊ ≤ ⌊β * b⌋₊ := by
    intro a b ha ha1 hb hab
    have hle : ⌊β * a⌋₊ ≤ ⌊β⌋₊ := Nat.floor_le_floor (by nlinarith)
    have h1 : ((⌊β * a⌋₊ : ℕ) : ℝ) / β ≤ a := by
      rw [div_le_iff₀ hβ0]; have := Nat.floor_le (show 0 ≤ β * a by positivity); linarith
    have h2 := hab _ (by omega) h1
    rw [div_le_iff₀ hβ0] at h2
    exact Nat.le_floor (by linarith)
  exact le_antisymm (key s s' hs hs1 hs' fun j hj => (hc j hj).1)
    (key s' s hs' hs'1 hs fun j hj => (hc j hj).2)

/-- Paper: c:ray-tori (proof), the half-open greedy rule: the first `J` greedy digits of
`s ∈ [0, 1)` depend only on which cuts of `cTermCuts β J` lie below `s`. -/
theorem cterm_digit_cuts (hβ : 1 < β) (J : ℕ) : ∀ s s' : ℝ, 0 ≤ s → s < 1 → 0 ≤ s' →
    s' < 1 → (∀ q ∈ cTermCuts β J, (q ≤ s ↔ q ≤ s')) → ∀ k < J, dg β s k = dg β s' k := by
  have hβ0 : 0 < β := by linarith
  induction J with
  | zero => intro s s' _ _ _ _ _ k hk; omega
  | succ J ih =>
    intro s s' hs hs1 hs' hs'1 hc k hk
    have hf : ⌊β * s⌋₊ = ⌊β * s'⌋₊ := cterm_floor_eq hβ hs hs1 hs' hs'1 fun j hj =>
      hc _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
    rcases k with _ | k
    · simp only [dg, Function.iterate_zero, id]; exact hf
    · have e1 := betaMap_eq_sub hβ hs
      have e2 := betaMap_eq_sub hβ hs'
      have hjle : ⌊β * s⌋₊ < ⌊β⌋₊ + 1 := by
        have : ⌊β * s⌋₊ ≤ ⌊β⌋₊ := Nat.floor_le_floor (by nlinarith)
        omega
      have hcT : ∀ q ∈ cTermCuts β J, (q ≤ betaMap β s ↔ q ≤ betaMap β s') := by
        intro q hq
        have hmem : (q + ⌊β * s⌋₊) / β ∈ cTermCuts β (J + 1) :=
          Finset.mem_union_right _ (Finset.mem_image.2
            ⟨(q, ⌊β * s⌋₊), Finset.mem_product.2 ⟨hq, Finset.mem_range.2 hjle⟩, rfl⟩)
        have := hc _ hmem
        rw [div_le_iff₀ hβ0, div_le_iff₀ hβ0] at this
        rw [e1, e2, ← hf]
        constructor
        · intro h; have := this.1 (by linarith); linarith
        · intro h; have := this.2 (by linarith); linarith
      have := ih (betaMap β s) (betaMap β s') (betaMap_nonneg β s) (betaMap_lt_one β s)
        (betaMap_nonneg β s') (betaMap_lt_one β s') hcT k (by omega)
      simpa only [dg, Function.iterate_succ_apply] using this

/-! ### Box tests on the cube -/

theorem cterm_aff_dev {m : Type} [Fintype m] (w : m → ℝ) {t : m → ℝ} (ht : t ∈ cTermCube m) :
    |∑ k, w k * t k| ≤ ∑ k, |w k| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have htk := ht k (Set.mem_univ k)
  rw [abs_mul]
  have : |t k| ≤ 1 := by rw [abs_le]; constructor <;> linarith [htk.1, htk.2]
  nlinarith [abs_nonneg (w k)]

/-- The integer window of an affine function on the cube. -/
def cTermWindow {m : Type} [Fintype m] (w : m → ℝ) (c : ℝ) : Finset ℤ :=
  Finset.Icc (⌊c⌋ - ⌈∑ k, |w k|⌉₊ - 2) (⌊c⌋ + ⌈∑ k, |w k|⌉₊ + 2)

theorem cterm_window_card {m : Type} [Fintype m] (w : m → ℝ) (c : ℝ) :
    ((cTermWindow w c).card : ℝ) ≤ 2 * ∑ k, |w k| + 7 := by
  unfold cTermWindow
  rw [Int.card_Icc]
  have h1 : ((⌈∑ k, |w k|⌉₊ : ℕ) : ℝ) ≤ ∑ k, |w k| + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have e : (⌊c⌋ + ⌈∑ k, |w k|⌉₊ + 2 + 1 - (⌊c⌋ - ⌈∑ k, |w k|⌉₊ - 2)) =
      ((2 * ⌈∑ k, |w k|⌉₊ + 5 : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.toNat_natCast]
  push_cast
  linarith

theorem cterm_round_mem_window {m : Type} [Fintype m] (w : m → ℝ) (c : ℝ) {t : m → ℝ}
    (ht : t ∈ cTermCube m) : round (∑ k, w k * t k + c) ∈ cTermWindow w c := by
  have hdev := cterm_aff_dev w ht
  have hr := abs_sub_round (∑ k, w k * t k + c)
  have hc1 := Int.floor_le c
  have hc2 := Int.lt_floor_add_one c
  have hW := Nat.le_ceil (∑ k, |w k|)
  rw [abs_le] at hdev
  rw [abs_le] at hr
  unfold cTermWindow
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊c⌋ - ⌈∑ k, |w k|⌉₊ - 2 : ℤ) : ℝ) < round (∑ k, w k * t k + c) := by
      push_cast; linarith
    exact_mod_cast this.le
  · have : (round (∑ k, w k * t k + c) : ℝ) < ((⌊c⌋ + ⌈∑ k, |w k|⌉₊ + 2 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this.le

/-- The box hyperplanes `y = m ± 1/2`, `y = m ± ε` of an affine function `y = w·t + c`. -/
def cTermBoxPlanes {m : Type} [Fintype m] (w : m → ℝ) (c ε : ℝ) : Finset ((m → ℝ) × ℝ) :=
  (cTermWindow w c ×ˢ ({1 / 2, -(1 / 2), ε, -ε} : Finset ℝ)).image
    fun p => (w, c - p.1 - p.2)

theorem cterm_boxPlanes_card {m : Type} [Fintype m] (w : m → ℝ) (c ε : ℝ) :
    ((cTermBoxPlanes w c ε).card : ℝ) ≤ 4 * (2 * ∑ k, |w k| + 7) := by
  unfold cTermBoxPlanes
  refine le_trans (Nat.cast_le.2 Finset.card_image_le) ?_
  rw [Finset.card_product]
  push_cast
  have h4 : (({1 / 2, -(1 / 2), ε, -ε} : Finset ℝ).card : ℝ) ≤ 4 := by
    exact_mod_cast Finset.card_le_four
  have hw := cterm_window_card w c
  have h0 : (0 : ℝ) ≤ ((cTermWindow w c).card : ℝ) := by positivity
  nlinarith

theorem cterm_round_eq_of_bounds {x : ℝ} {n : ℤ} (h1 : (n : ℝ) - 1 / 2 ≤ x) (h2 : x < n + 1 / 2) :
    round x = n := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

/-- Paper: c:ray-tori (proof). On the cube, the lattice point `round y` and the box test
`dZ(y) < ε` of an affine function `y` are determined by the signs on the box hyperplanes. -/
theorem cterm_box_signs {m : Type} [Fintype m] (w : m → ℝ) (c ε : ℝ) {t t' : m → ℝ}
    (ht : t ∈ cTermCube m) (_ht' : t' ∈ cTermCube m)
    (hs : ∀ p ∈ cTermBoxPlanes w c ε,
      SignType.sign (cTermAff p t) = SignType.sign (cTermAff p t')) :
    round (∑ k, w k * t k + c) = round (∑ k, w k * t' k + c) ∧
      (dZ (∑ k, w k * t k + c) < ε ↔ dZ (∑ k, w k * t' k + c) < ε) := by
  set y := ∑ k, w k * t k + c with hy
  set y' := ∑ k, w k * t' k + c with hy'
  have hmem := cterm_round_mem_window w c ht
  have hpl : ∀ δ ∈ ({1 / 2, -(1 / 2), ε, -ε} : Finset ℝ),
      SignType.sign (y - round y - δ) = SignType.sign (y' - round y - δ) := by
    intro δ hδ
    have := hs (w, c - round y - δ) (Finset.mem_image.2
      ⟨(round y, δ), Finset.mem_product.2 ⟨hmem, hδ⟩, rfl⟩)
    simp only [cTermAff] at this
    convert this using 2 <;> ring
  have hr := abs_sub_round y
  rw [abs_le] at hr
  have hround : round y' = round y := by
    have h1 := (cterm_sign_eq_nonneg (hpl (-(1 / 2)) (by simp))).1 (by linarith)
    have h2 := (cterm_sign_eq_neg (hpl (1 / 2) (by simp))).1 (by
      have : y - round y < 1 / 2 ∨ y - round y = 1 / 2 := by
        rcases lt_or_eq_of_le hr.2 with h | h
        · exact Or.inl h
        · exact Or.inr h
      rcases this with h | h
      · linarith
      · exfalso
        have : round y = round y + 1 := by
          have := cterm_round_eq_of_bounds (x := y) (n := round y + 1)
            (by push_cast; linarith) (by push_cast; linarith)
          exact this
        omega)
    exact cterm_round_eq_of_bounds (by linarith) (by linarith)
  refine ⟨hround.symm, ?_⟩
  unfold dZ
  rw [hround]
  have hp := cterm_sign_eq_neg (hpl ε (by simp))
  have hm := cterm_sign_eq_pos (hpl (-ε) (by simp))
  rw [abs_lt, abs_lt]
  constructor
  · intro h
    exact ⟨by linarith [hm.1 (by linarith [h.1])], by linarith [hp.1 (by linarith [h.2])]⟩
  · intro h
    exact ⟨by linarith [hm.2 (by linarith [h.1])], by linarith [hp.2 (by linarith [h.2])]⟩

end GelfondSarnak.PisotNumeration
