import GelfondSarnak.Pisot.Fejer
import GelfondSarnak.PisotNumeration.CTermStatement

/-!
# Grid points near hyperplanes

Paper, Lemma `c:table-modes` (proof): "the `ρ`-neighbourhood of the at most `H^C`
hyperplanes and of the boundary of the cube has measure `O(H^Cρ)`; the same holds for the
proportion of grid cells meeting it".

The basic count: among the `G^m` grid points `c/G`, at most `(2rmG + 1)G^{m−1}` lie in the
slab `|a·t + b| ≤ r‖a‖₁` of a nonzero affine function (split off the coordinate where `|a_i|`
is maximal; on each line in that direction the slab contains at most `2rmG + 1` grid points).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- A set of grid indices of real spread at most `D` has at most `D + 1` elements. -/
theorem cterm_spread_card {G : ℕ} (S : Finset (Fin G)) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ j1 ∈ S, ∀ j2 ∈ S, ((j1 : ℕ) : ℝ) - (j2 : ℕ) ≤ D) : (S.card : ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty, Nat.cast_zero]; linarith
  set jmin := S.min' hS
  set jmax := S.max' hS
  have hsub : S.image (fun j : Fin G => (j : ℕ)) ⊆ Icc (jmin : ℕ) (jmax : ℕ) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact mem_Icc.2 ⟨S.min'_le j hj, S.le_max' j hj⟩
  have hcard : S.card = (S.image (fun j : Fin G => (j : ℕ))).card :=
    (card_image_of_injective _ Fin.val_injective).symm
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 := h jmax (S.max'_mem hS) jmin (S.min'_mem hS)
  have h3 : (jmin : ℕ) ≤ jmax := S.min'_le _ (S.max'_mem hS)
  rw [hcard]
  have h4 : (((jmax : ℕ) + 1 - jmin : ℕ) : ℝ) = (jmax : ℕ) + 1 - (jmin : ℕ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  calc ((S.image (fun j : Fin G => (j : ℕ))).card : ℝ) ≤ (((jmax : ℕ) + 1 - jmin : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ D + 1 := by rw [h4]; linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Paper: c:table-modes (proof). Grid points in a slab of a nonzero affine function. -/
theorem cterm_slab_card (G : ℕ) (hG : 0 < G) (a : ι → ℝ) (ha : a ≠ 0) (b r : ℝ) (hr : 0 ≤ r) :
    ((((univ : Finset (ι → Fin G)).filter
        (fun c => |∑ i, a i * gridPt G c i + b| ≤ r * ∑ i, |a i|)).card : ℕ) : ℝ) ≤
      (2 * r * Fintype.card ι * G + 1) * (G : ℝ) ^ (Fintype.card ι - 1) := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ha (funext fun i => isEmptyElim i)
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => |a i|)
  have hai0 : 0 < |a i0| := by
    by_contra h
    push Not at h
    apply ha
    funext i
    have := (hi0 i).trans h
    simpa using abs_nonpos_iff.1 this
  have hsum : ∑ i, |a i| ≤ Fintype.card ι * |a i0| := by
    calc ∑ i, |a i| ≤ ∑ _i : ι, |a i0| := sum_le_sum fun i _ => hi0 i
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  set e := Equiv.funSplitAt i0 (Fin G) with he
  set P : (ι → Fin G) → Prop := fun c => |∑ i, a i * gridPt G c i + b| ≤ r * ∑ i, |a i| with hP
  -- the fibres along the coordinate `i0`
  have hfib : ∀ z : {j // j ≠ i0} → Fin G,
      (((univ : Finset (Fin G)).filter (fun j => P (e.symm (j, z)))).card : ℝ) ≤
        2 * r * Fintype.card ι * G + 1 := by
    intro z
    have hD : 0 ≤ 2 * r * Fintype.card ι * G := by positivity
    refine (cterm_spread_card _ _ hD fun j1 hj1 j2 hj2 => ?_).trans le_rfl
    have h1 := (mem_filter.1 hj1).2
    have h2 := (mem_filter.1 hj2).2
    simp only [hP] at h1 h2
    set x1 := e.symm (j1, z)
    set x2 := e.symm (j2, z)
    have hx1 : x1 i0 = j1 := by
      show e.symm (j1, z) i0 = j1; simp [he]
    have hx2 : x2 i0 = j2 := by
      show e.symm (j2, z) i0 = j2; simp [he]
    have hxo : ∀ i, i ≠ i0 → x1 i = x2 i := by
      intro i hi
      show e.symm (j1, z) i = e.symm (j2, z) i
      simp [he, hi]
    have hdiff : (∑ i, a i * gridPt G x1 i + b) - (∑ i, a i * gridPt G x2 i + b) =
        a i0 * ((((j1 : ℕ) : ℝ) - (j2 : ℕ)) / G) := by
      rw [add_sub_add_right_eq_sub, ← sum_sub_distrib, sum_eq_single i0]
      · simp only [gridPt, hx1, hx2]; ring
      · intro i _ hi; simp only [gridPt, hxo i hi]; ring
      · simp
    have habs : |a i0| * |(((j1 : ℕ) : ℝ) - (j2 : ℕ)) / G| ≤ 2 * (r * ∑ i, |a i|) := by
      rw [← abs_mul, ← hdiff]
      calc _ ≤ |∑ i, a i * gridPt G x1 i + b| + |∑ i, a i * gridPt G x2 i + b| := abs_sub _ _
        _ ≤ _ := by linarith
    rw [abs_div, abs_of_pos hGR] at habs
    have h3 : |a i0| * |((j1 : ℕ) : ℝ) - (j2 : ℕ)| ≤ 2 * r * (Fintype.card ι * |a i0|) * G := by
      have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * r by positivity)
      rw [mul_div_assoc', div_le_iff₀ hGR] at habs
      nlinarith
    have h4 : |((j1 : ℕ) : ℝ) - (j2 : ℕ)| ≤ 2 * r * Fintype.card ι * G := by
      have : |a i0| * |((j1 : ℕ) : ℝ) - (j2 : ℕ)| ≤ |a i0| * (2 * r * Fintype.card ι * G) := by
        linarith
      exact le_of_mul_le_mul_left this hai0
    exact (le_abs_self _).trans h4
  -- sum over the fibres
  have hcard : ((univ : Finset (ι → Fin G)).filter P).card =
      ∑ z : {j // j ≠ i0} → Fin G, ((univ : Finset (Fin G)).filter (fun j => P (e.symm (j, z)))).card := by
    rw [card_eq_sum_ones, sum_filter]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun z _ => ?_
    rw [card_eq_sum_ones, sum_filter]
  rw [hcard]
  push_cast
  calc ∑ z : {j // j ≠ i0} → Fin G,
        (((univ : Finset (Fin G)).filter (fun j => P (e.symm (j, z)))).card : ℝ)
      ≤ ∑ _z : {j // j ≠ i0} → Fin G, (2 * r * Fintype.card ι * G + 1) := sum_le_sum fun z _ => hfib z
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      congr 1
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      push_cast; ring

omit [DecidableEq ι] in
theorem cterm_sign_eq_of_close {x y : ℝ} (h : |x - y| < |y|) :
    SignType.sign x = SignType.sign y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [abs_of_neg hy] at h
    have : x < 0 := by linarith [abs_lt.1 h]
    rw [sign_neg hy, sign_neg this]
  · rw [hy, abs_zero] at h; exact absurd (abs_nonneg _) (not_le.2 h)
  · rw [abs_of_pos hy] at h
    have : 0 < x := by linarith [abs_lt.1 h]
    rw [sign_pos hy, sign_pos this]

/-- The three ways a point of `[0,1)` can be `ρ`-close modulo one to another one. -/
theorem cterm_near_cases {x z ρ : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hz : 0 ≤ z) (hz1 : z < 1)
    (hρ : ρ ≤ 1 / 2) (h : dZ (x - z) < ρ) :
    |x - z| < ρ ∨ (1 - ρ < x ∧ z < ρ) ∨ (x < ρ ∧ 1 - ρ < z) := by
  have h' : |x - z - (round (x - z) : ℝ)| < ρ := h
  set m0 := round (x - z)
  have hm1 : (m0 : ℝ) < 2 := by linarith [(abs_lt.1 h').1]
  have hm2 : (-2 : ℝ) < m0 := by linarith [(abs_lt.1 h').2]
  have hm : m0 = 0 ∨ m0 = 1 ∨ m0 = -1 := by
    have h1 : m0 < 2 := by exact_mod_cast hm1
    have h2 : -2 < m0 := by exact_mod_cast hm2
    omega
  rcases hm with hm | hm | hm
  · left; rw [hm] at h'; simpa using h'
  · right; left; rw [hm] at h'; push_cast at h'
    constructor <;> linarith [(abs_lt.1 h').1, (abs_lt.1 h').2]
  · right; right; rw [hm] at h'; push_cast at h'
    constructor <;> linarith [(abs_lt.1 h').1, (abs_lt.1 h').2]

omit [Fintype ι] [DecidableEq ι] in
theorem cterm_gridPt_mem {G : ℕ} (hG : 0 < G) (c : ι → Fin G) :
    gridPt G c ∈ cTermCube ι := by
  simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, gridPt, Set.mem_Ico]
  intro i
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hGR]
  exact_mod_cast (c i).2

/-- The bad set of `c:table-modes`: the `ρ`-neighbourhood of the boundary of the cube and the
`ρ‖a‖₁`-slabs of the hyperplanes. -/
def cTermBad (F : Finset ((ι → ℝ) × ℝ)) (ρ : ℝ) : Set (ι → ℝ) :=
  {y | (∃ i, y i < ρ ∨ 1 - ρ ≤ y i) ∨ ∃ p ∈ F, |∑ i, p.1 i * y i + p.2| ≤ ρ * ∑ i, |p.1 i|}

omit [DecidableEq ι] in
theorem cterm_aff_sub_le (a y z : ι → ℝ) (b r : ℝ) (h : ∀ i, |y i - z i| ≤ r) :
    |(∑ i, a i * y i + b) - (∑ i, a i * z i + b)| ≤ r * ∑ i, |a i| := by
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq ι] in
/-- Paper: c:table-modes (proof). Off the bad set, every grid point that is `ρ`-near `y`
modulo `ℤ^m` lies in the cell of `y`. -/
theorem cterm_hloc {f : (ι → ℝ) → ℂ} {F : Finset ((ι → ℝ) × ℝ)}
    (hf : ∀ t ∈ cTermCube ι, ∀ t' ∈ cTermCube ι,
      (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
        SignType.sign (∑ k, p.1 k * t' k + p.2)) → f t = f t')
    {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {G : ℕ} (hG : 0 < G) {y : ι → ℝ} (hy : y ∈ cTermCube ι)
    (hyb : y ∉ cTermBad F ρ) (c : ι → Fin G) (hc : Near ρ y (gridPt G c)) :
    f (gridPt G c) = f y := by
  simp only [cTermBad, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hyb
  obtain ⟨hyb1, hyb2⟩ := hyb
  have hgm := cterm_gridPt_mem hG c
  simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hy hgm
  have hclose : ∀ i, |y i - gridPt G c i| < ρ := by
    intro i
    have := hyb1 i
    rcases cterm_near_cases (hy i).1 (hy i).2 (hgm i).1 (hgm i).2 hρ (hc i) with h | h | h
    · exact h
    · linarith [this.2, h.1]
    · linarith [this.1, h.1]
  refine hf _ (cterm_gridPt_mem hG c) y (by simpa [cTermCube] using hy) fun p hp => ?_
  apply cterm_sign_eq_of_close
  have h1 := cterm_aff_sub_le p.1 (gridPt G c) y p.2 ρ fun i => by
    rw [abs_sub_comm]; exact (hclose i).le
  exact h1.trans_lt (hyb2 p hp)

/-- The grid points in a slab, as a finset. -/
def cTermSlab (G : ℕ) (a : ι → ℝ) (b r : ℝ) : Finset (ι → Fin G) :=
  (univ : Finset (ι → Fin G)).filter (fun c => |∑ i, a i * gridPt G c i + b| ≤ r * ∑ i, |a i|)

theorem cterm_single_slab {G : ℕ} (i : ι) (b r : ℝ) (c : ι → Fin G) :
    c ∈ cTermSlab G (Pi.single i 1) b r ↔ |gridPt G c i + b| ≤ r := by
  simp only [cTermSlab, mem_filter, mem_univ, true_and]
  have h1 : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j * gridPt G c j = gridPt G c i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have h2 : ∑ j, |(Pi.single i (1 : ℝ) : ι → ℝ) j| = 1 := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [h1, h2, mul_one]

open Classical in
/-- Paper: c:table-modes (proof). The grid points `ρ`-near the bad set. -/
theorem cterm_near_bad_card (G : ℕ) (hG : 0 < G) (F : Finset ((ι → ℝ) × ℝ))
    (hF0 : ∀ p ∈ F, p.1 ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    ((((univ : Finset (ι → Fin G)).filter
        (fun c => ∃ e ∈ cTermCube ι ∩ cTermBad F ρ, Near ρ e (gridPt G c))).card : ℕ) : ℝ) ≤
      (2 * Fintype.card ι + F.card) * ((4 * ρ * Fintype.card ι * G + 1) *
        (G : ℝ) ^ (Fintype.card ι - 1)) := by
  classical
  set bnd : ℝ := (2 * (2 * ρ) * Fintype.card ι * G + 1) * (G : ℝ) ^ (Fintype.card ι - 1)
  have hbnd : bnd = (4 * ρ * Fintype.card ι * G + 1) * (G : ℝ) ^ (Fintype.card ι - 1) := by
    ring
  have hsub : (univ : Finset (ι → Fin G)).filter
      (fun c => ∃ e ∈ cTermCube ι ∩ cTermBad F ρ, Near ρ e (gridPt G c)) ⊆
      (univ.biUnion fun i => cTermSlab G (Pi.single i 1) 0 (2 * ρ) ∪
        cTermSlab G (Pi.single i 1) (-1) (2 * ρ)) ∪
      F.biUnion fun p => cTermSlab G p.1 p.2 (2 * ρ) := by
    intro c hc
    obtain ⟨e, ⟨he, heb⟩, hnear⟩ := (mem_filter.1 hc).2
    have hgm := cterm_gridPt_mem hG c
    simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at he hgm
    by_cases hbd : ∃ i, e i < ρ ∨ 1 - ρ ≤ e i
    · obtain ⟨i, hi⟩ := hbd
      refine mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ _, ?_⟩)
      rw [mem_union, cterm_single_slab, cterm_single_slab]
      have hz0 := (hgm i).1
      have hz1 := (hgm i).2
      rcases cterm_near_cases (he i).1 (he i).2 hz0 hz1 hρ2 (hnear i) with h | h | h
      · rcases hi with hi | hi
        · left; rw [add_zero, abs_of_nonneg hz0]; linarith [(abs_lt.1 h).1]
        · right; rw [abs_le]; constructor <;> linarith [(abs_lt.1 h).2]
      · left; rw [add_zero, abs_of_nonneg hz0]; linarith
      · right; rw [abs_le]; constructor <;> linarith
    · push Not at hbd
      have hbd' : ¬ ∃ i, e i < ρ ∨ 1 - ρ ≤ e i := by
        rintro ⟨i, hi⟩; rcases hi with hi | hi <;> linarith [hbd i]
      have heb' : ∃ p ∈ F, |∑ i, p.1 i * e i + p.2| ≤ ρ * ∑ i, |p.1 i| := by
        rcases heb with h | h
        · exact absurd h hbd'
        · exact h
      obtain ⟨p, hp, hpe⟩ := heb'
      refine mem_union_right _ (mem_biUnion.2 ⟨p, hp, ?_⟩)
      simp only [cTermSlab, mem_filter, mem_univ, true_and]
      have hclose : ∀ i, |gridPt G c i - e i| ≤ ρ := by
        intro i
        rcases cterm_near_cases (he i).1 (he i).2 (hgm i).1 (hgm i).2 hρ2 (hnear i) with h | h | h
        · rw [abs_sub_comm]; exact h.le
        · linarith [(hbd i).2]
        · linarith [(hbd i).1]
      have h1 := cterm_aff_sub_le p.1 (gridPt G c) e p.2 ρ hclose
      have h2 : |∑ i, p.1 i * gridPt G c i + p.2| ≤
          |(∑ i, p.1 i * gridPt G c i + p.2) - (∑ i, p.1 i * e i + p.2)| +
            |∑ i, p.1 i * e i + p.2| := by
        have := abs_add_le ((∑ i, p.1 i * gridPt G c i + p.2) - (∑ i, p.1 i * e i + p.2))
          (∑ i, p.1 i * e i + p.2)
        rwa [sub_add_cancel] at this
      linarith
  have hslab : ∀ a : ι → ℝ, a ≠ 0 → ∀ b : ℝ,
      ((cTermSlab G a b (2 * ρ)).card : ℝ) ≤ bnd := fun a ha b =>
    cterm_slab_card G hG a ha b (2 * ρ) (by linarith)
  have hsingle : ∀ i : ι, (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := by
    intro i h
    have := congrFun h i
    simp at this
  calc _ ≤ ((((univ.biUnion fun i => cTermSlab G (Pi.single i 1) 0 (2 * ρ) ∪
        cTermSlab G (Pi.single i 1) (-1) (2 * ρ)) ∪
      F.biUnion fun p => cTermSlab G p.1 p.2 (2 * ρ)).card : ℕ) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ i : ι, (bnd + bnd) + ∑ _p ∈ F, bnd := by
        refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
        push_cast
        refine add_le_add ?_ ?_
        · refine (Nat.cast_le.2 card_biUnion_le).trans ?_
          push_cast
          refine sum_le_sum fun i _ => ?_
          refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
          push_cast
          exact add_le_add (hslab _ (hsingle i) _) (hslab _ (hsingle i) _)
        · refine (Nat.cast_le.2 card_biUnion_le).trans ?_
          push_cast
          exact sum_le_sum fun p hp => hslab _ (hF0 p hp) _
    _ = _ := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, hbnd]; ring

/-- Paper: c:table-modes (proof). The grid cells whose corner is `1/G`-close to a hyperplane. -/
theorem cterm_bad_box_card (G : ℕ) (hG : 0 < G) (F : Finset ((ι → ℝ) × ℝ))
    (hF0 : ∀ p ∈ F, p.1 ≠ 0) :
    (((F.biUnion fun p => cTermSlab G p.1 p.2 (1 / G)).card : ℕ) : ℝ) ≤
      F.card * ((2 * Fintype.card ι + 1) * (G : ℝ) ^ (Fintype.card ι - 1)) := by
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  calc ∑ p ∈ F, ((cTermSlab G p.1 p.2 (1 / G)).card : ℝ) ≤
      ∑ _p ∈ F, ((2 * Fintype.card ι + 1) * (G : ℝ) ^ (Fintype.card ι - 1)) := by
        refine sum_le_sum fun p hp => ?_
        have := cterm_slab_card G hG p.1 (hF0 p hp) p.2 (1 / G) (by positivity)
        have e : 2 * (1 / (G : ℝ)) * Fintype.card ι * G = 2 * Fintype.card ι := by
          field_simp
        rw [e] at this
        exact this
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end GelfondSarnak.PisotNumeration
