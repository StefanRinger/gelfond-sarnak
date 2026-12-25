import GelfondSarnak.PisotNumeration.CQuadReflect
import GelfondSarnak.PisotNumeration.CTermStatement

/-!
# The digit `e_0` as a reading of the torus point (positive norm)

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness` (the coding rectangles) and the
proof of Theorem `c:quadratic-character` for positive norm: "The digit `e_0(v)` is a fixed
piecewise constant function of `p_1(v)`, with finitely many segment cuts."

For `σ = 1` the lift of `p_1(v) = (−v/β, 0) (mod Γ)` in the reflected coding rectangles is
`(−r_1, y_1)` (`cquad_lift`, `cquad_lift_valid`). Lattice translates differ by `(g, g')`,
`g = M + Kβ ∈ ℤ[β]`; two lifts in the rectangles coincide (`cquad_unique`). For a point
`c = (c₀, c₁)` in lattice coordinates (the embedding point `c₀(1, 1) + c₁(β, γ)`), the candidates
are `ρ = (c₀ + m) + (c₁ + k)β`, `y = −((c₀ + m) + (c₁ + k)γ)`, `(m, k) ∈ ℤ²`;
`cqRead q B c₀ c₁` sums `⌊βρ⌋` over the valid candidates in a finite box `B`.

* `cqRead_eq`: at a point congruent to that of an integer `v ≥ 0`, with all valid candidates in
  `B`, the reading is `e_0(v)`;
* `cquad_valid_box`: valid candidates of a bounded point lie in a fixed box;
* `cqRead_line_congr`: along an affine line `c = αζ + κ` the reading is determined by the signs
  of finitely many affine functions of `ζ` (the segment cuts);
* `cq_piecewise_pullback`: such functions pulled back by an affine map of the parameter cube are
  constant off finitely many hyperplanes (`CTermPiecewise`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

namespace CQuadData

variable (q : CQuadData)

/-- The half-open reflected coding rectangles: `0 ≤ ρ < 1`, `0 ≤ y < β`, `y ≠ β − 1`, and
`y > β − 1` only above the restricted cap `ρ < c`. -/
def Valid (ρ y : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ y ∧ y < q.β ∧ y ≠ q.β - 1 ∧ ¬ (q.cap ≤ ρ ∧ q.β - 1 < y)

/-- Paper: c:quadratic-finiteness ("every interior lift is unique"). Two valid lifts that
differ by a lattice vector `(M + Kβ, M + Kγ)` coincide. -/
theorem cquad_unique (h : q.σ = 1) {ρ y ρ' y' : ℝ} (hv : q.Valid ρ y) (hv' : q.Valid ρ' y')
    (M K : ℤ) (h1 : ρ - ρ' = M + K * q.β) (h2 : y' - y = M + K * q.γ) : M = 0 ∧ K = 0 := by
  obtain ⟨ha3, hb1, hb2, hg0, hg1, hg2⟩ := q.pos_range h
  obtain ⟨hA, -, -, hc0, hc1, hβc, hAc, -⟩ := q.pos_facts h
  have ha3' : (3 : ℝ) ≤ q.a := by exact_mod_cast ha3
  have hs := q.sum_eq
  obtain ⟨r0, r1, y0, y1, yne, ycap⟩ := hv
  obtain ⟨r0', r1', y0', y1', yne', ycap'⟩ := hv'
  have hK : (K : ℝ) * (q.β - q.γ) = (ρ - ρ') - (y' - y) := by rw [h1, h2]; ring
  have hKlo : -2 < K := by
    by_contra hc; push Not at hc
    have : (K : ℝ) ≤ -2 := by exact_mod_cast hc
    nlinarith
  have hKhi : K < 2 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ≤ K := by exact_mod_cast hc
    nlinarith
  have hcapv : q.cap = q.β - (q.a - 1) := by unfold cap; rw [hA]
  rcases (show K = -1 ∨ K = 0 ∨ K = 1 by omega) with hK1 | hK0 | hK1
  · -- `K = −1`: `M ∈ {a − 1, a}`
    subst hK1
    have hMlo : q.a - 1 ≤ M := by
      have : ((q.a - 1 : ℤ) : ℝ) - 1 < M := by push_cast; push_cast at h1; linarith
      have : q.a - 1 - 1 < M := by exact_mod_cast this
      omega
    have hMhi : M ≤ q.a := by
      have : (M : ℝ) < q.a + 1 := by push_cast at h1; linarith
      have : M < q.a + 1 := by exact_mod_cast this
      omega
    rcases (show M = q.a - 1 ∨ M = q.a by omega) with hM | hM
    · subst hM
      push_cast at h1 h2
      exact absurd ⟨by rw [hcapv]; linarith, lt_of_le_of_ne (by linarith) (Ne.symm yne')⟩ ycap'
    · subst hM
      push_cast at h2
      linarith
  · subst hK0
    push_cast at h1
    have : (M : ℝ) < 1 := by linarith
    have : (-1 : ℝ) < M := by linarith
    exact ⟨by
      have h3 : M < 1 := by exact_mod_cast (show (M : ℝ) < 1 by linarith)
      have h4 : -1 < M := by exact_mod_cast (show (-1 : ℝ) < M by linarith)
      omega, rfl⟩
  · subst hK1
    have hMlo : -q.a ≤ M := by
      have : (-q.a : ℝ) - 1 < M := by push_cast at h1; linarith
      have : -q.a - 1 < M := by exact_mod_cast this
      omega
    have hMhi : M ≤ 1 - q.a := by
      have : (M : ℝ) < 1 - (q.a - 1) := by push_cast at h1; linarith
      have : M < 1 - (q.a - 1) := by exact_mod_cast this
      omega
    rcases (show M = -q.a ∨ M = 1 - q.a by omega) with hM | hM
    · subst hM
      push_cast at h2
      linarith
    · subst hM
      push_cast at h1 h2
      exact absurd ⟨by rw [hcapv]; linarith, lt_of_le_of_ne (by linarith) (Ne.symm yne)⟩ ycap

/-- The candidate `ρ = (c₀ + m) + (c₁ + k)β`. -/
def candR (c₀ c₁ : ℝ) (p : ℤ × ℤ) : ℝ := (c₀ + p.1) + (c₁ + p.2) * q.β

/-- The candidate `y = −((c₀ + m) + (c₁ + k)γ)`. -/
def candY (c₀ c₁ : ℝ) (p : ℤ × ℤ) : ℝ := -((c₀ + p.1) + (c₁ + p.2) * q.γ)

open Classical in
/-- The reading: `⌊βρ⌋` summed over the valid candidates in the box `B`. -/
def cqRead (B : Finset (ℤ × ℤ)) (c₀ c₁ : ℝ) : ℕ :=
  ∑ p ∈ B, if q.Valid (q.candR c₀ c₁ p) (q.candY c₀ c₁ p) then ⌊q.β * q.candR c₀ c₁ p⌋₊ else 0

/-- Paper: c:quadratic-character (positive norm). At a point congruent to `p_1(v)` the reading
is `e_0(v)`, provided all valid candidates lie in `B`. -/
theorem cqRead_eq (h : q.σ = 1) (B : Finset (ℤ × ℤ)) (v : ℕ) (c₀ c₁ : ℝ) (z₀ z₁ : ℤ)
    (hc1 : c₀ + c₁ * q.β = z₀ + z₁ * q.β) (hc2 : c₀ + c₁ * q.γ = z₀ + z₁ * q.γ - v * q.β)
    (hB : ∀ p : ℤ × ℤ, q.Valid (q.candR c₀ c₁ p) (q.candY c₀ c₁ p) → p ∈ B) :
    q.cqRead B c₀ c₁ = digitAt q.β v 0 := by
  classical
  obtain ⟨m, k, hmk, hmk'⟩ := q.cquad_lift h v
  obtain ⟨r0, r1, y0, y1, yne, ycap, hdig⟩ := q.cquad_lift_valid h v
  set p₀ : ℤ × ℤ := (m - z₀, k - z₁) with hp₀
  have hR : ∀ p : ℤ × ℤ, q.candR c₀ c₁ p = (z₀ + p.1) + (z₁ + p.2) * q.β := by
    intro p; unfold candR; linarith
  have hY : ∀ p : ℤ × ℤ, q.candY c₀ c₁ p = v * q.β - ((z₀ + p.1) + (z₁ + p.2) * q.γ) := by
    intro p; unfold candY; linarith
  have hR0 : q.candR c₀ c₁ p₀ = cqRem q.β v 1 := by rw [hR, hmk, hp₀]; push_cast; ring
  have hY0 : q.candY c₀ c₁ p₀ = q.β * cqRem q.β v 0 := by rw [hY, ← hmk', hp₀]; push_cast; ring
  have hv0 : q.Valid (q.candR c₀ c₁ p₀) (q.candY c₀ c₁ p₀) := by
    rw [hR0, hY0]; exact ⟨r0, r1, y0, y1, yne, ycap⟩
  have honly : ∀ p : ℤ × ℤ, q.Valid (q.candR c₀ c₁ p) (q.candY c₀ c₁ p) → p = p₀ := by
    intro p hp
    obtain ⟨hM, hK⟩ := q.cquad_unique h hv0 hp (p₀.1 - p.1) (p₀.2 - p.2)
      (by rw [hR, hR]; push_cast; ring) (by rw [hY, hY]; push_cast; ring)
    ext <;> omega
  unfold cqRead
  rw [sum_eq_single_of_mem p₀ (hB p₀ hv0) (fun p _ hp => by
    rw [if_neg (fun hv => hp (honly p hv))]), if_pos hv0, hR0, hdig]

/-- Paper: c:quadratic-finiteness. Valid candidates of a point with `|c₀|, |c₁| ≤ R₀` lie in
the box `[−R, R]²`, `R = ⌈R₀ + 2β + 3⌉`. -/
theorem cquad_valid_box (h : q.σ = 1) {R₀ c₀ c₁ : ℝ} (h0 : |c₀| ≤ R₀) (h1 : |c₁| ≤ R₀)
    (p : ℤ × ℤ) (hp : q.Valid (q.candR c₀ c₁ p) (q.candY c₀ c₁ p)) :
    p ∈ Icc (-⌈R₀ + 2 * q.β + 3⌉) ⌈R₀ + 2 * q.β + 3⌉ ×ˢ
      Icc (-⌈R₀ + 2 * q.β + 3⌉) ⌈R₀ + 2 * q.β + 3⌉ := by
  obtain ⟨ha3, hb1, hb2, hg0, hg1, hg2⟩ := q.pos_range h
  have ha3' : (3 : ℝ) ≤ q.a := by exact_mod_cast ha3
  have hs := q.sum_eq
  obtain ⟨r0, r1, y0, y1, -, -⟩ := hp
  unfold candR at r0 r1
  unfold candY at y0 y1
  have hsum : (c₁ + p.2) * (q.β - q.γ) = q.candR c₀ c₁ p + q.candY c₀ c₁ p := by
    unfold candR candY; ring
  unfold candR candY at hsum
  have hk0 : 0 ≤ c₁ + p.2 := by
    by_contra hc; push Not at hc; nlinarith
  have hk2 : c₁ + p.2 < 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hm0 : -2 * q.β < c₀ + p.1 := by nlinarith
  have hm1 : c₀ + p.1 < 1 := by nlinarith
  have hR := Int.le_ceil (R₀ + 2 * q.β + 3)
  rw [abs_le] at h0 h1
  simp only [mem_product, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith

/-! ### Sign-determinacy along affine lines -/

theorem cq_sign_iff {x x' : ℝ} (hs : SignType.sign x = SignType.sign x') :
    (0 ≤ x ↔ 0 ≤ x') ∧ (x < 0 ↔ x' < 0) ∧ (0 < x ↔ 0 < x') ∧ (x = 0 ↔ x' = 0) := by
  have e1 : x < 0 ↔ x' < 0 := by rw [← sign_eq_neg_one_iff, hs, sign_eq_neg_one_iff]
  have e2 : 0 < x ↔ 0 < x' := by rw [← sign_eq_one_iff, hs, sign_eq_one_iff]
  have e3 : x = 0 ↔ x' = 0 := by rw [← sign_eq_zero_iff, hs, sign_eq_zero_iff]
  refine ⟨?_, e1, e2, e3⟩
  rw [← not_lt, ← not_lt, e1]

/-- The thresholds of `ρ`: `1`, `c` and `i/β`, `i ≤ A + 1`. -/
def thrR : Finset ℝ :=
  insert 1 (insert q.cap ((range (q.A + 2)).image fun i : ℕ => (i : ℝ) / q.β))

/-- The thresholds of `y`: `0`, `β`, `β − 1`. -/
def thrY : Finset ℝ := {0, q.β, q.β - 1}

/-- The affine functions of `ζ` whose signs determine the reading along `c = αζ + κ`. -/
def lineFam (B : Finset (ℤ × ℤ)) (α₀ κ₀ α₁ κ₁ : ℝ) : Finset (ℝ × ℝ) :=
  (B ×ˢ q.thrR).image (fun x => (α₀ + α₁ * q.β, (κ₀ + x.1.1 + (κ₁ + x.1.2) * q.β) - x.2)) ∪
  (B ×ˢ q.thrY).image (fun x => (-(α₀ + α₁ * q.γ), -(κ₀ + x.1.1 + (κ₁ + x.1.2) * q.γ) - x.2))

theorem lineFam_card (B : Finset (ℤ × ℤ)) (α₀ κ₀ α₁ κ₁ : ℝ) :
    (q.lineFam B α₀ κ₀ α₁ κ₁).card ≤ B.card * (q.A + 7) := by
  unfold lineFam
  refine (card_union_le _ _).trans ?_
  have h1 : (q.thrR).card ≤ q.A + 4 := by
    unfold thrR
    refine (card_insert_le _ _).trans ?_
    have := (card_insert_le q.cap ((range (q.A + 2)).image fun i : ℕ => (i : ℝ) / q.β)).trans
      (Nat.succ_le_succ (card_image_le.trans (card_range _).le))
    omega
  have h2 : (q.thrY).card ≤ 3 := by
    unfold thrY; exact (card_insert_le _ _).trans (by
      have := card_insert_le q.β ({q.β - 1} : Finset ℝ); simp at this ⊢; omega)
  have e1 := (card_image_le (s := B ×ˢ q.thrR)
    (f := fun x => (α₀ + α₁ * q.β, (κ₀ + x.1.1 + (κ₁ + x.1.2) * q.β) - x.2)))
  have e2 := (card_image_le (s := B ×ˢ q.thrY)
    (f := fun x => (-(α₀ + α₁ * q.γ), -(κ₀ + x.1.1 + (κ₁ + x.1.2) * q.γ) - x.2)))
  rw [card_product] at e1 e2
  have := Nat.mul_le_mul_left B.card h1
  have := Nat.mul_le_mul_left B.card h2
  nlinarith

/-- Paper: c:quadratic-character (positive norm, "finitely many segment cuts"). Along an
affine line `c = (α₀ζ + κ₀, α₁ζ + κ₁)` the reading depends only on the signs of the functions
of `lineFam`. -/
theorem cqRead_line_congr (h : q.σ = 1) (B : Finset (ℤ × ℤ)) (α₀ κ₀ α₁ κ₁ ζ ζ' : ℝ)
    (hs : ∀ p ∈ q.lineFam B α₀ κ₀ α₁ κ₁,
      SignType.sign (p.1 * ζ + p.2) = SignType.sign (p.1 * ζ' + p.2)) :
    q.cqRead B (α₀ * ζ + κ₀) (α₁ * ζ + κ₁) = q.cqRead B (α₀ * ζ' + κ₀) (α₁ * ζ' + κ₁) := by
  classical
  obtain ⟨hA, -, -, hc0, hc1, hβc, hAc, -⟩ := q.pos_facts h
  have hb0 := q.beta_pos
  unfold cqRead
  refine sum_congr rfl fun p hp => ?_
  set ρ := q.candR (α₀ * ζ + κ₀) (α₁ * ζ + κ₁) p with hρ
  set ρ' := q.candR (α₀ * ζ' + κ₀) (α₁ * ζ' + κ₁) p with hρ'
  set y := q.candY (α₀ * ζ + κ₀) (α₁ * ζ + κ₁) p with hy
  set y' := q.candY (α₀ * ζ' + κ₀) (α₁ * ζ' + κ₁) p with hy'
  have hR : ∀ τ ∈ q.thrR, SignType.sign (ρ - τ) = SignType.sign (ρ' - τ) := by
    intro τ hτ
    have := hs _ (mem_union_left _ (mem_image_of_mem _
      (show (p, τ) ∈ B ×ˢ q.thrR from mem_product.2 ⟨hp, hτ⟩)))
    simp only at this
    rw [show ρ - τ = (α₀ + α₁ * q.β) * ζ + (κ₀ + p.1 + (κ₁ + p.2) * q.β - τ) by
        rw [hρ]; unfold candR; ring,
      show ρ' - τ = (α₀ + α₁ * q.β) * ζ' + (κ₀ + p.1 + (κ₁ + p.2) * q.β - τ) by
        rw [hρ']; unfold candR; ring]
    exact this
  have hY : ∀ τ ∈ q.thrY, SignType.sign (y - τ) = SignType.sign (y' - τ) := by
    intro τ hτ
    have := hs _ (mem_union_right _ (mem_image_of_mem _
      (show (p, τ) ∈ B ×ˢ q.thrY from mem_product.2 ⟨hp, hτ⟩)))
    simp only at this
    rw [show y - τ = -(α₀ + α₁ * q.γ) * ζ + (-(κ₀ + p.1 + (κ₁ + p.2) * q.γ) - τ) by
        rw [hy]; unfold candY; ring,
      show y' - τ = -(α₀ + α₁ * q.γ) * ζ' + (-(κ₀ + p.1 + (κ₁ + p.2) * q.γ) - τ) by
        rw [hy']; unfold candY; ring]
    exact this
  have hR0 := cq_sign_iff (hR 0 (by
    unfold thrR
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩))))
  have hR1 := cq_sign_iff (hR 1 (by unfold thrR; simp))
  have hRc := cq_sign_iff (hR q.cap (by unfold thrR; simp))
  have hY0 := cq_sign_iff (hY 0 (by unfold thrY; simp))
  have hYb := cq_sign_iff (hY q.β (by unfold thrY; simp))
  have hYb1 := cq_sign_iff (hY (q.β - 1) (by unfold thrY; simp))
  simp only [sub_zero, sub_nonneg, sub_neg, sub_pos, sub_eq_zero] at hR0 hR1 hRc hY0 hYb hYb1
  have hval : q.Valid ρ y ↔ q.Valid ρ' y' := by
    unfold Valid
    simp only [ne_eq, hR0.1, hR1.2.1, hY0.1, hYb.2.1, hYb1.2.2.2, hRc.1, hYb1.2.2.1]
  by_cases hv : q.Valid ρ y
  · have hv' := hval.1 hv
    rw [if_pos hv, if_pos hv']
    obtain ⟨r0, r1, -⟩ := hv
    obtain ⟨r0', r1', -⟩ := hv'
    set n := ⌊q.β * ρ⌋₊ with hn
    have hn1 : (n : ℝ) ≤ q.β * ρ := Nat.floor_le (by positivity)
    have hn2 : q.β * ρ < n + 1 := Nat.lt_floor_add_one _
    have hnA : n ≤ q.A := by
      have : q.β * ρ < q.β := by nlinarith
      have : (n : ℝ) < q.A + 1 := by linarith
      have : n < q.A + 1 := by exact_mod_cast this
      omega
    have hth : ∀ i : ℕ, i < q.A + 2 → (i : ℝ) / q.β ∈ q.thrR := fun i hi => by
      unfold thrR; exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_range.2 hi)))
    have h1 := cq_sign_iff (hR _ (hth n (by omega)))
    have h2 := cq_sign_iff (hR _ (hth (n + 1) (by omega)))
    have e1 : (n : ℝ) / q.β ≤ ρ := by rw [div_le_iff₀ hb0]; linarith
    have e2 : ρ < ((n + 1 : ℕ) : ℝ) / q.β := by rw [lt_div_iff₀ hb0]; push_cast; linarith
    have e1' : (n : ℝ) / q.β ≤ ρ' := by have := h1.1.1 (by linarith); linarith
    have e2' : ρ' < ((n + 1 : ℕ) : ℝ) / q.β := by have := h2.2.1.1 (by linarith); linarith
    symm
    rw [Nat.floor_eq_iff (by positivity)]
    rw [div_le_iff₀ hb0] at e1'
    rw [lt_div_iff₀ hb0] at e2'
    push_cast at e2'
    constructor <;> linarith
  · rw [if_neg hv, if_neg (fun hv' => hv (hval.2 hv'))]

end CQuadData

/-! ### Pulling back by an affine map of the parameter cube -/

/-- Paper: c:quadratic-character (positive norm). A function of `ζ` determined by the signs
of the affine functions in `F₁`, composed with an affine map `t ↦ ζ₀ + ∑ A_k t_k`, is constant
off at most `|F₁|` hyperplanes of the parameter cube. -/
theorem cq_piecewise_pullback {ι : Type} [Fintype ι] (G : ℝ → ℂ) (F₁ : Finset (ℝ × ℝ))
    (hG : ∀ ζ ζ', (∀ p ∈ F₁, SignType.sign (p.1 * ζ + p.2) = SignType.sign (p.1 * ζ' + p.2)) →
      G ζ = G ζ')
    (ζ₀ : ℝ) (Av : ι → ℝ) :
    CTermPiecewise (fun t => G (ζ₀ + ∑ k, Av k * t k)) F₁.card := by
  classical
  by_cases hA : Av = 0
  · refine ⟨∅, by simp, by simp, fun t _ t' _ _ => ?_⟩
    simp [hA]
  refine ⟨(F₁.filter fun p => p.1 ≠ 0).image fun p => (p.1 • Av, p.1 * ζ₀ + p.2), ?_, ?_, ?_⟩
  · exact_mod_cast (card_image_le.trans (card_filter_le _ _))
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
    have h1 := (mem_filter.1 hp').2
    intro h0
    exact hA (smul_eq_zero.1 h0 |>.resolve_left h1)
  · intro t _ t' _ hs
    refine hG _ _ fun p hp => ?_
    by_cases hp1 : p.1 = 0
    · rw [hp1]; simp
    · have := hs _ (mem_image_of_mem _ (mem_filter.2 ⟨hp, hp1⟩))
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have e : ∀ s : ι → ℝ, p.1 * (ζ₀ + ∑ k, Av k * s k) + p.2 =
          ∑ k, p.1 * Av k * s k + (p.1 * ζ₀ + p.2) := by
        intro s; rw [mul_add, mul_sum]; ring_nf
      rw [e, e]
      exact this

end GelfondSarnak.PisotNumeration
