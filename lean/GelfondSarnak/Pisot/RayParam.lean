import GelfondSarnak.Pisot.E2Count

/-!
# The ray parameter torus (Appendix C, Lemma `c:ray-tori`; Appendix E, Lemma `d:low-boundary`)

"Lemma `c:ray-tori` writes the ray direction in lattice coordinates as
`(c + U(β,…,β^{d−1})^t)/M₀` with integral data. … On each class modulo `M₀`, the parameters
`(β,…,β^{d−1})^t n/M₀ mod 1` are equidistributed, by geometric sums and the power basis."

* `exists_common_den`: finitely many elements of `ℚ(β)` have integer power-basis coordinates
  after multiplication by one common positive integer `M`;
* `ray_nonres`: the rotation by `(β^j)_{1 ≤ j < d}` is nonresonant at every degree (the power
  basis is linearly independent over `ℚ`). This replaces the nonresonance of the joint trial
  torus, which fails at degrees beyond `β^{gap}`;
* `dZ_intMul_le`, `dZ_lin_le`: `‖∑ U_j s_j‖ ≤ ∑ |U_j| ‖s_j‖` modulo one;
* `tableFun_add_int`: the table function is periodic;
* `card_line_slab_le`, `card_line_annulus_le`: along a grid line with integral slope `w` the
  chart remainder is within `δ` of a cut at `O(∏(2D|w_k|+3)(δG/|phys w| + 1))` grid points, and
  a box coordinate is near the box boundary at `O(D|w| (δG + 1))` grid points.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Lemma `c:ray-tori` for finitely many levels with one common denominator: the ray direction
at the level `lev i` and scale `D` is `∑_j (β^j/M) V_{i,j}` with integer vectors `V_{i,j}`. -/
theorem rayDirection_levels (D : ℕ) {T : ℕ} (lev : Fin T → ℕ) :
    ∃ (M : ℕ) (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ), 0 < M ∧
      ∀ (s : ℝ) (i : Fin T), physPoint β (-(s / (D * β ^ lev i))) =
        fun k => ∑ j : Fin (dimP β), s * β ^ (j : ℕ) / M * (V i j k : ℝ) := by
  set x : Fin T × Fin (dimP β) → Fld β :=
    fun p => -(((D : Fld β) * gen β ^ lev p.1)⁻¹ * dualB β p.2) with hx
  obtain ⟨M, z, hM, hz⟩ := exists_common_den
    (fun p : (Fin T × Fin (dimP β)) × Fin (dimP β) => (pbasis β).basis.repr (x p.1) p.2)
  refine ⟨M, fun i j k => z ((i, k), j), hM, fun s i => ?_⟩
  funext k
  have hxk : ((x (i, k) : Fld β) : ℝ) = -(((D : ℝ) * β ^ lev i)⁻¹ * eta β k) := by
    rw [hx]; simp only; push_cast; rfl
  have h1 := coe_eq_sum_repr (x (i, k))
  rw [hxk] at h1
  have e : physPoint β (-(s / (D * β ^ lev i))) k = s * -(((D : ℝ) * β ^ lev i)⁻¹ * eta β k) := by
    unfold physPoint; rw [div_eq_mul_inv]; ring
  rw [e, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (((pbasis β).basis.repr (x (i, k)) j : ℚ) : ℝ) = (z ((i, k), j) : ℝ) / M from
    hz ((i, k), j)]
  ring

theorem dZ_intMul_le (m : ℤ) (x : ℝ) : dZ ((m : ℝ) * x) ≤ |(m : ℝ)| * dZ x := by
  rcases le_total 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show ((k : ℤ) : ℝ) = (k : ℝ) by norm_cast, abs_of_nonneg (Nat.cast_nonneg k)]
    exact dZ_natMul_le k x
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hm
    subst hk
    rw [show ((-(k : ℤ) : ℤ) : ℝ) = -(k : ℝ) by push_cast; ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg k), neg_mul, dZ_neg]
    exact dZ_natMul_le k x

/-- Modulo one, an integral combination is controlled by its coefficients. -/
theorem dZ_lin_le {ι : Type} (s : Finset ι) (U : ι → ℤ) (x : ι → ℝ) :
    dZ (∑ j ∈ s, (U j : ℝ) * x j) ≤ ∑ j ∈ s, |(U j : ℝ)| * dZ (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (dZ_intCast 0).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dZ_add_le _ _).trans (add_le_add (dZ_intMul_le _ _) ih)

theorem boxTest_add_int {D : ℕ} {P : Fin (dimP β) → ℝ} {ε : ℝ} (y : Fin (dimP β) → ℝ)
    (e : Fin (dimP β) → ℤ) :
    boxTest D P ε (fun k => y k + e k) ↔ boxTest D P ε y := by
  have h : ∀ k, dZ ((D : ℝ) * (y k + e k) - P k) = dZ ((D : ℝ) * y k - P k) := fun k => by
    rw [show (D : ℝ) * (y k + e k) - P k = ((D : ℝ) * y k - P k) + (((D : ℤ) * e k : ℤ) : ℝ) by
      push_cast; ring, dZ_add_int]
  simp only [boxTest, h]

theorem boxVec_add_int (D : ℕ) (P : Fin (dimP β) → ℝ) (y : Fin (dimP β) → ℝ)
    (e : Fin (dimP β) → ℤ) :
    boxVec D P (fun k => y k + e k) = fun k => boxVec D P y k + (D : ℤ) * e k := by
  funext k
  unfold boxVec
  rw [show (D : ℝ) * (y k + e k) - P k = ((D : ℝ) * y k - P k) + (((D : ℤ) * e k : ℤ) : ℝ) by
    push_cast; ring, round_add_intCast]

theorem chartRem_add_int (D : ℕ) (P : Fin (dimP β) → ℝ) (J₀ : ℕ) (t : ℝ)
    (y : Fin (dimP β) → ℝ) (e : Fin (dimP β) → ℤ) :
    chartRem β D P J₀ t (fun k => y k + e k) = chartRem β D P J₀ t y := by
  unfold chartRem
  rw [boxVec_add_int]
  congr 3
  unfold phys
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- Grid points of `Fin G` in a slab of an affine function with nonzero slope `w`. -/
theorem card_grid_slab_le {G : ℕ} (hG : 0 < G) {w : ℝ} (hw : w ≠ 0) (x0 : ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    (((univ : Finset (Fin G)).filter fun g : Fin G =>
      |w * (((g : ℕ) : ℝ) / G) - x0| ≤ ℓ).card : ℝ) ≤ 2 * ℓ * G / |w| + 1 := by
  classical
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hw0 : 0 < |w| := abs_pos.2 hw
  set A := (univ : Finset (Fin G)).filter fun g : Fin G => |w * (((g : ℕ) : ℝ) / G) - x0| ≤ ℓ
  set f : Fin G → ℝ := fun g => ((g : ℕ) : ℝ) / G with hf
  have hinj : Set.InjOn f A := by
    intro g _ g' _ h
    simp only [hf] at h
    rw [div_left_inj' hGr.ne'] at h
    exact Fin.ext (by exact_mod_cast h)
  rw [← Finset.card_image_of_injOn hinj]
  have hmem : ∀ x ∈ A.image f, x0 / w - ℓ / |w| ≤ x ∧ x ≤ x0 / w + ℓ / |w| := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter] at hg
    have h1 : |f g - x0 / w| ≤ ℓ / |w| := by
      rw [le_div_iff₀ hw0, ← abs_mul, sub_mul, div_mul_cancel₀ _ hw, mul_comm]
      exact hg.2
    rw [abs_le] at h1
    constructor <;> linarith
  have hsep : ∀ x ∈ A.image f, ∀ y ∈ A.image f, x ≠ y → 1 / (G : ℝ) ≤ |x - y| := by
    intro x hx y hy hxy
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.1 hy
    simp only [hf] at hxy ⊢
    rw [← sub_div, abs_div, abs_of_pos hGr]
    refine div_le_div_of_nonneg_right ?_ hGr.le
    have hne : ((g : ℕ) : ℤ) ≠ ((g' : ℕ) : ℤ) := by
      intro h; apply hxy; congr 2; exact_mod_cast h
    have : (1 : ℝ) ≤ |(((g : ℕ) : ℤ) : ℝ) - (((g' : ℕ) : ℤ) : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
    simpa using this
  have := card_le_of_spaced (A.image f) (by positivity) (by
      have : 0 ≤ ℓ / |w| := by positivity
      linarith) hmem hsep
  calc ((A.image f).card : ℝ) ≤ (x0 / w + ℓ / |w| - (x0 / w - ℓ / |w|)) / (1 / G) + 1 := this
    _ = 2 * ℓ * G / |w| + 1 := by field_simp; ring

theorem abs_round_sub_round_le (x x0 : ℝ) : |((round x - round x0 : ℤ) : ℝ)| ≤ |x - x0| + 1 := by
  have h1 := abs_sub_round x
  have h2 := abs_sub_round x0
  push_cast
  rw [abs_le] at h1 h2 ⊢
  have := le_abs_self (x - x0)
  have := neg_abs_le (x - x0)
  constructor <;> linarith

/-- Paper, Appendix E, Lemma `d:low-boundary` (slab count on a parameter line): along a grid
line with integral slope `w` the chart remainder is within `δ` of `q` at
`∏_k (2D|w_k|+3) (2δG/(β^{J₀}D|phys w|) + 1)` grid points at most. -/
theorem card_line_slab_le (hβ : 1 < β) {D : ℕ} (hD : 0 < D) (P : Fin (dimP β) → ℝ) (J₀ : ℕ)
    (t : ℝ) (y0 : Fin (dimP β) → ℝ) (w : Fin (dimP β) → ℤ)
    (hw : phys β (fun k => (w k : ℝ)) ≠ 0) (q : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {G : ℕ} (hG : 0 < G) :
    (((univ : Finset (Fin G)).filter fun g : Fin G =>
      |chartRem β D P J₀ t (fun k => y0 k + ((g : ℕ) : ℝ) / G * w k) - q| ≤ δ).card : ℝ) ≤
      (∏ k, (2 * D * (w k).natAbs + 3 : ℕ)) *
        (2 * (δ / β ^ J₀) * G / |(D : ℝ) * phys β (fun k => (w k : ℝ))| + 1) := by
  classical
  have hβ0 : 0 < β := by linarith
  have hpJ : 0 < β ^ J₀ := pow_pos hβ0 _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set A := (univ : Finset (Fin G)).filter fun g : Fin G =>
    |chartRem β D P J₀ t (fun k => y0 k + ((g : ℕ) : ℝ) / G * w k) - q| ≤ δ with hA
  set bv : Fin G → Fin (dimP β) → ℤ :=
    fun g => boxVec D P (fun k => y0 k + ((g : ℕ) : ℝ) / G * w k) with hbv
  set c0 : Fin (dimP β) → ℤ := fun k => round ((D : ℝ) * y0 k - P k) with hc0
  set Box := Fintype.piFinset fun k => Finset.Icc (c0 k - (D * (w k).natAbs + 1 : ℕ))
    (c0 k + (D * (w k).natAbs + 1 : ℕ)) with hBox
  have hsubBox : A.image bv ⊆ Box := by
    intro V hV
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hV
    rw [hBox, Fintype.mem_piFinset]
    intro k
    have hg01 : 0 ≤ ((g : ℕ) : ℝ) / G ∧ ((g : ℕ) : ℝ) / G ≤ 1 := by
      have hGr : (0 : ℝ) < G := by exact_mod_cast hG
      refine ⟨by positivity, (div_le_one hGr).2 (by exact_mod_cast g.2.le)⟩
    have hdiff := abs_round_sub_round_le ((D : ℝ) * (y0 k + ((g : ℕ) : ℝ) / G * w k) - P k)
      ((D : ℝ) * y0 k - P k)
    have hx : |(D : ℝ) * (y0 k + ((g : ℕ) : ℝ) / G * w k) - P k - ((D : ℝ) * y0 k - P k)| ≤
        D * (w k).natAbs := by
      rw [show (D : ℝ) * (y0 k + ((g : ℕ) : ℝ) / G * w k) - P k - ((D : ℝ) * y0 k - P k) =
        (D : ℝ) * (((g : ℕ) : ℝ) / G) * w k by ring, abs_mul, abs_mul, abs_of_pos hDr,
        abs_of_nonneg hg01.1]
      have : |((w k : ℤ) : ℝ)| = ((w k).natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]
      have h0 : (0 : ℝ) ≤ ((w k).natAbs : ℝ) := Nat.cast_nonneg _
      calc (D : ℝ) * (((g : ℕ) : ℝ) / G) * ((w k).natAbs : ℝ) ≤ (D : ℝ) * 1 * ((w k).natAbs : ℝ) := by
            gcongr; exact hg01.2
        _ = _ := by ring
    have h3 : ((|bv g k - c0 k| : ℤ) : ℝ) ≤ (((D * (w k).natAbs + 1 : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      have e : ((bv g k - c0 k : ℤ) : ℝ) = ((round ((D : ℝ) * (y0 k + ((g : ℕ) : ℝ) / G * w k) - P k)
          - round ((D : ℝ) * y0 k - P k) : ℤ) : ℝ) := rfl
      rw [e]
      push_cast
      have hnat : (((w k).natAbs : ℕ) : ℝ) = |((w k : ℤ) : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hnat] at hx
      push_cast at hdiff ⊢
      linarith [hdiff, hx]
    have hz' : |bv g k - c0 k| ≤ ((D * (w k).natAbs + 1 : ℕ) : ℤ) := by exact_mod_cast h3
    rw [abs_le] at hz'
    rw [Finset.mem_Icc]
    constructor <;> linarith
  have hcardBox : Box.card = ∏ k, (2 * D * (w k).natAbs + 3 : ℕ) := by
    rw [hBox, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Int.card_Icc, mul_assoc]
    generalize D * (w k).natAbs = m
    omega
  -- fibres of the lattice vector
  have hfib : ∀ V ∈ A.image bv, ((A.filter fun g => bv g = V).card : ℝ) ≤
      2 * (δ / β ^ J₀) * G / |(D : ℝ) * phys β (fun k => (w k : ℝ))| + 1 := by
    intro V _
    have hsub : (A.filter fun g => bv g = V) ⊆ (univ : Finset (Fin G)).filter fun g : Fin G =>
        |(D : ℝ) * phys β (fun k => (w k : ℝ)) * (((g : ℕ) : ℝ) / G) -
          (-(D * phys β y0) + phys β (fun k => (V k : ℝ)) - t - q / β ^ J₀)| ≤ δ / β ^ J₀ := by
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      obtain ⟨hgA, hgV⟩ := hg
      rw [hA, Finset.mem_filter] at hgA
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hgA.2
      unfold chartRem at h1
      have hbvV : boxVec D P (fun k => y0 k + ((g : ℕ) : ℝ) / G * w k) = V := hgV
      rw [hbvV] at h1
      have hph : phys β (fun k => (D : ℝ) * (y0 k + ((g : ℕ) : ℝ) / G * w k) - (V k : ℝ)) =
          D * phys β y0 + (D : ℝ) * (((g : ℕ) : ℝ) / G) * phys β (fun k => (w k : ℝ)) -
            phys β (fun k => (V k : ℝ)) := by
        unfold phys
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hph] at h1
      rw [le_div_iff₀ hpJ]
      calc |(D : ℝ) * phys β (fun k => (w k : ℝ)) * (((g : ℕ) : ℝ) / G) -
            (-(D * phys β y0) + phys β (fun k => (V k : ℝ)) - t - q / β ^ J₀)| * β ^ J₀
          = |-(β ^ J₀ * (D * phys β y0 + (D : ℝ) * (((g : ℕ) : ℝ) / G) *
              phys β (fun k => (w k : ℝ)) - phys β (fun k => (V k : ℝ)) + t)) - q| := by
            rw [← abs_of_pos hpJ, ← abs_mul, abs_of_pos hpJ, ← abs_neg]
            congr 1
            field_simp
            ring
        _ ≤ δ := h1
    refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
    have hw' : (D : ℝ) * phys β (fun k => (w k : ℝ)) ≠ 0 := mul_ne_zero hDr.ne' hw
    exact card_grid_slab_le hG hw' _ (by positivity)
  rw [Finset.card_eq_sum_card_image bv A]
  push_cast
  calc ∑ V ∈ A.image bv, ((A.filter fun g => bv g = V).card : ℝ)
      ≤ ∑ V ∈ A.image bv, (2 * (δ / β ^ J₀) * G / |(D : ℝ) * phys β (fun k => (w k : ℝ))| + 1) :=
        Finset.sum_le_sum hfib
    _ = ((A.image bv).card : ℝ) *
          (2 * (δ / β ^ J₀) * G / |(D : ℝ) * phys β (fun k => (w k : ℝ))| + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Box.card : ℝ) *
          (2 * (δ / β ^ J₀) * G / |(D : ℝ) * phys β (fun k => (w k : ℝ))| + 1) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubBox)
          (by positivity)
    _ = _ := by rw [hcardBox]; push_cast; ring

/-- Annulus count on a parameter line with integral slope `w ≠ 0`. -/
theorem card_line_annulus_le {D : ℕ} (hD : 0 < D) (y0 : ℝ) {w : ℤ} (hw : w ≠ 0) (p ε : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {G : ℕ} (hG : 0 < G) :
    (((univ : Finset (Fin G)).filter fun g : Fin G =>
      |dZ ((D : ℝ) * (y0 + ((g : ℕ) : ℝ) / G * w) - p) - ε| < δ).card : ℝ) ≤
      2 * ((D * w.natAbs + 5) * (2 * δ * G + 1)) := by
  have hDw : 0 < D * w.natAbs := Nat.mul_pos hD (Int.natAbs_pos.2 hw)
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have e : ∀ g : Fin G, dZ ((D : ℝ) * (y0 + ((g : ℕ) : ℝ) / G * w) - p) =
        dZ (((D * w.natAbs : ℕ) : ℝ) * ((g : ℕ) : ℝ) / G - ((D : ℝ) * y0 - p)) := by
      intro g
      rw [← dZ_neg]
      congr 1
      have : ((w.natAbs : ℕ) : ℝ) = -(w : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hneg)]
      push_cast
      rw [this]
      ring
    simp only [e]
    have := card_annulus_le hG hDw ((D : ℝ) * y0 - p) ε hδ
    push_cast at this ⊢
    exact this
  · have e : ∀ g : Fin G, dZ ((D : ℝ) * (y0 + ((g : ℕ) : ℝ) / G * w) - p) =
        dZ (((D * w.natAbs : ℕ) : ℝ) * ((g : ℕ) : ℝ) / G - (p - (D : ℝ) * y0)) := by
      intro g
      congr 1
      have : ((w.natAbs : ℕ) : ℝ) = (w : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]
      push_cast
      rw [this]
      ring
    simp only [e]
    have := card_annulus_le hG hDw (p - (D : ℝ) * y0) ε hδ
    push_cast at this ⊢
    exact this

section Frame

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The table function is periodic modulo `ℤ^{T×d}`. -/
theorem tableFun_add_int (hW : WeakFiniteness) (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ) (L : ℕ)
    (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) {t : ℝ} (htZ : t ∈ ZInv β) (K : ℕ) {T : ℕ}
    (lev : Fin T → ℕ) (U : Finset (S → S)) (Th : ℕ) (Y : Fin T × Fin (dimP β) → ℝ)
    (e : Fin T × Fin (dimP β) → ℤ) :
    tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th (fun x => Y x + e x) =
      tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _)) P ε J₀ t K lev U Th Y := by
  classical
  set D := Fr.D0 (Nat.succ_pos ⌊β⌋₊) with hD
  have hsame : ∀ i, boxTest D P ε (fun k => Y (i, k) + e (i, k)) ↔ boxTest D P ε (fun k => Y (i, k)) :=
    fun i => boxTest_add_int (fun k => Y (i, k)) (fun k => e (i, k))
  by_cases hne : ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).Nonempty
  · set i := ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).min' hne with hi
    have hmem := Finset.min'_mem _ hne
    rw [← hi, Finset.mem_filter] at hmem
    have hfirst : ∀ i' < i, ¬ boxTest D P ε (fun k => Y (i', k)) := by
      intro i' hi' hb
      have hmem' : i' ∈ (Finset.univ : Finset (Fin T)).filter
          fun i => boxTest D P ε (fun k => Y (i, k)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
      have := Finset.min'_le _ i' hmem'
      rw [← hi] at this
      exact absurd hi' (not_lt.2 this)
    rw [tableFun_eq Fr tab I L D P ε J₀ t K lev U Th Y i hmem.2 hfirst,
      tableFun_eq Fr tab I L D P ε J₀ t K lev U Th (fun x => Y x + e x) i ((hsame i).2 hmem.2)
        (fun i' hi' hb => hfirst i' hi' ((hsame i').1 hb))]
    have hr := chartRem_add_int D P J₀ t (fun k => Y (i, k)) (fun k => e (i, k))
    have hv := boxVec_add_int D P (fun k => Y (i, k)) (fun k => e (i, k))
    rw [hr, hv, chartXi_shift hW hP Fr J₀ htZ]
  · have hne' : ¬ ((Finset.univ : Finset (Fin T)).filter
        fun i => boxTest D P ε (fun k => Y (i, k) + e (i, k))).Nonempty := by
      rwa [Finset.filter_congr fun i _ => hsame i]
    unfold tableFun
    rw [dif_neg hne, dif_neg hne']

end Frame

end

end GelfondSarnak.Pisot
