import GelfondSarnak.PisotNumeration.COstMain
import GelfondSarnak.PisotNumeration.COstRPiece
import GelfondSarnak.PisotResidues.ResGenPiece

/-!
# Theorem `c:residue-orbits`, Ostrowski branch: prefixes and arcs

Paper, proof of Theorem `c:residue-orbits` (Ostrowski digits): "choose `L` minimal with
`q_L ≥ X^ε`. The highest digit of a prefix of length `L` is constant on at most `A+1` intervals of
prefix ranks. If its lower rank `a` and `a+r-1` lie in the same interval, all higher digits of
`v, …, v+r-1` agree, by the adjacency rule. At most `(A+1)r` prefix ranks fail this condition.
Their circle measure is `O(q_L^{-1})` by (c:ostrowski-arcs) … Off this set, the correction factor
is a function of the prefix, constant on at most `q_L` arcs."

* `rooGood`, `roo_digit_shift`: if the top digit of the prefix `u = prefixVal L v` is constant on
  `u, …, u+h-1` (all below `q_L`), then `z(v+i) - z(v) = z(u+i) - z(u)` for `i < h`;
* `rooBad`, `roo_bad_card`: at most `(A+3)h` prefix ranks are bad;
* `roo_cellIndex_add_int`, `roo_cellIndex_const`: the level-`L` cell index is `1`-periodic and
  constant between the `q_L` left arc endpoints;
* `roo_cell_piecewise`, `roo_piecewise_two`: functions of `cellIndex_L(d t)` (and of a second arc
  reading) are constant off `O(d q_L)` hyperplanes of the one-dimensional cube;
* `roo_haar_bad`: the Haar measure of the bad cells is at most `6 |Bad| · 2/q_L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Good prefixes and the digit shift -/

/-- A prefix rank `u` at level `L` is good for width `h`: `u + i < q_L` and the top digit
`d_{L-1}` of `u + i` equals that of `u`, for all `i < h`. -/
def rooGood (a : ℕ → ℕ) (L h u : ℕ) : Prop :=
  ∀ i < h, u + i < q a L ∧ digit a (L - 1) (u + i) = digit a (L - 1) u

/-- Paper: c:residue-orbits (proof), the adjacency rule: on a good prefix the higher digits of
`v` and `v + i` agree, so `z(v+i) - z(v) = z(u+i) - z(u)` with `u` the prefix rank. -/
theorem roo_digit_shift (hb : Bounded a A) {L h v i : ℕ} (hL : 1 ≤ L)
    (hg : rooGood a L h (prefixVal a L v)) (hi : i < h) :
    (z a (v + i) : ℤ) - z a v =
      (z a (prefixVal a L v + i) : ℤ) - z a (prefixVal a L v) := by
  set u := prefixVal a L v with hu
  set w := u + i with hw
  obtain ⟨hwq, hdw⟩ := hg i hi
  set H := v + i + L + 1 with hH
  have hvH : v + i < q a H := lt_of_lt_of_le (by omega) (cost_q_ge hb H)
  have hvH' : v < q a H := by omega
  have hLH : L ≤ H := by omega
  set d' : ℕ → ℕ := fun j => if j < L then digit a j w else digit a j v with hd'
  have hvadm := cost_digit_adm hb v
  have hwadm := cost_digit_adm hb w
  have hdu : ∀ j, j < L → digit a j u = digit a j v := fun j hj => by
    rw [hu, cost_digit_prefixVal hb, if_pos hj]
  have hadm : Admissible a d' := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [hd', if_pos (show 0 < L by omega)]
      exact hwadm.1
    · rcases lt_trichotomy j L with hjL | rfl | hjL
      · simp only [hd', if_pos hjL, if_pos (show j - 1 < L by omega)]
        exact hwadm.2 j hj
      · simp only [hd', lt_irrefl, if_false, if_pos (show j - 1 < j by omega)]
        refine ⟨(hvadm.2 j hj).1, fun hmax => ?_⟩
        have h0 := (hvadm.2 j hj).2 hmax
        rw [hdw, hdu _ (by omega)]
        exact h0
      · simp only [hd', if_neg (show ¬ j < L by omega), if_neg (show ¬ j - 1 < L by omega)]
        exact hvadm.2 j hj
  have hsupp : SupportedBelow d' H := fun j hj => by
    simp only [hd', if_neg (show ¬ j < L by omega)]
    exact cost_digit_ge hb hvH' hj
  have htail : v = u + ∑ j ∈ Ico L H, digit a j v * q a j := by
    have h1 := cost_value_digit hb hvH'
    unfold value at h1
    rw [← sum_range_add_sum_Ico _ hLH] at h1
    rw [hu]
    unfold prefixVal value
    beta_reduce at h1 ⊢
    omega
  have hval : value a d' H = v + i := by
    unfold value
    rw [← sum_range_add_sum_Ico _ hLH]
    have e1 : ∑ j ∈ range L, d' j * q a j = w := by
      rw [hw, ← cost_value_digit hb hwq]
      unfold value
      exact sum_congr rfl fun j hj => by simp [hd', mem_range.1 hj, hw]
    have e2 : ∑ j ∈ Ico L H, d' j * q a j = ∑ j ∈ Ico L H, digit a j v * q a j :=
      sum_congr rfl fun j hj => by simp [hd', (mem_Ico.1 hj).1]
    rw [e1, e2, hw]
    omega
  have huniq := cost_digit_unique hb hadm hsupp
  rw [hval] at huniq
  have hz1 : z a (v + i) = ∑ j ∈ range L, digit a j w + ∑ j ∈ Ico L H, digit a j v := by
    rw [cost_z_eq hb hvH, ← sum_range_add_sum_Ico _ hLH]
    congr 1
    · exact sum_congr rfl fun j hj => by
        rw [congrFun huniq j]; simp [hd', mem_range.1 hj]
    · exact sum_congr rfl fun j hj => by
        rw [congrFun huniq j]; simp [hd', (mem_Ico.1 hj).1]
  have hz2 : z a v = ∑ j ∈ range L, digit a j v + ∑ j ∈ Ico L H, digit a j v := by
    rw [cost_z_eq hb hvH', ← sum_range_add_sum_Ico _ hLH]
  have hz3 : z a w = ∑ j ∈ range L, digit a j w := cost_z_eq hb hwq
  have hz4 : z a u = ∑ j ∈ range L, digit a j v := by
    rw [cost_z_eq hb (cost_prefixVal_lt hb L v)]
    exact sum_congr rfl fun j hj => hdu j (mem_range.1 hj)
  rw [hz1, hz2, hz3, hz4]
  push_cast
  ring

/-! ### Counting bad prefixes -/

open Classical in
/-- The bad prefix ranks `u < q_L`. -/
def rooBad (a : ℕ → ℕ) (L h : ℕ) : Finset ℕ := (range (q a L)).filter fun u => ¬ rooGood a L h u

/-- The top digit of `w < q_{L+1}` is `w / q_L`. -/
theorem roo_digit_top (hb : Bounded a A) {L w : ℕ} (hw : w < q a (L + 1)) :
    digit a L w = w / q a L := by
  rw [cost_digit_eq hb hw]
  simp [dBelow]

/-- Paper: c:residue-orbits (proof): at most `(A+3)h` prefix ranks are bad. -/
theorem roo_bad_card (hb : Bounded a A) {L : ℕ} (hL : 1 ≤ L) (h : ℕ) :
    (rooBad a L h).card ≤ (A + 3) * h := by
  classical
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  set Q := q a L' with hQ
  have hQ1 : 1 ≤ Q := cost_q_pos hb L'
  have hqQ : q a (L' + 1) ≤ (A + 1) * Q := cost_q_succ_le hb L'
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : rooBad a (L' + 1) 0 = ∅ := by
      unfold rooBad
      rw [filter_eq_empty_iff]
      intro u _ hu
      exact hu fun i hi => absurd hi (Nat.not_lt_zero _)
    rw [this]; simp
  set S₁ := (range (q a (L' + 1))).filter fun u => q a (L' + 1) < u + h with hS₁
  set S₂ := (range (q a (L' + 1))).filter fun u => (u + h - 1) / Q ≠ u / Q with hS₂
  have hsub : rooBad a (L' + 1) h ⊆ S₁ ∪ S₂ := by
    intro u hu
    simp only [rooBad, mem_filter, mem_range] at hu
    obtain ⟨huq, hbad⟩ := hu
    rw [mem_union]
    by_cases h1 : q a (L' + 1) < u + h
    · exact Or.inl (mem_filter.2 ⟨mem_range.2 huq, h1⟩)
    · right
      refine mem_filter.2 ⟨mem_range.2 huq, fun heq => hbad fun i hi => ?_⟩
      have hlt : u + i < q a (L' + 1) := by omega
      refine ⟨hlt, ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [roo_digit_top hb hlt, roo_digit_top hb huq, ← hQ]
      have m1 : u / Q ≤ (u + i) / Q := Nat.div_le_div_right (by omega)
      have m2 : (u + i) / Q ≤ (u + h - 1) / Q := Nat.div_le_div_right (by omega)
      omega
  have hc1 : S₁.card ≤ h := by
    have : S₁ ⊆ Ico (q a (L' + 1) - h) (q a (L' + 1)) := by
      intro u hu
      simp only [hS₁, mem_filter, mem_range] at hu
      exact mem_Ico.2 ⟨by omega, hu.1⟩
    exact (card_le_card this).trans (by rw [Nat.card_Ico]; omega)
  have hc2 : S₂.card ≤ (A + 1) * h := by
    have hmap : Set.InjOn (fun u => (u / Q, Q - 1 - u % Q)) (S₂ : Set ℕ) := by
      intro u hu u' hu' heq
      obtain ⟨hq1, hq2⟩ := Prod.mk.inj heq
      have h1 := Nat.mod_lt u (show 0 < Q by omega)
      have h2 := Nat.mod_lt u' (show 0 < Q by omega)
      have e1 := Nat.div_add_mod u Q
      have e2 := Nat.div_add_mod u' Q
      rw [hq1] at e1
      omega
    have hmaps : ∀ u ∈ S₂, (fun u => (u / Q, Q - 1 - u % Q)) u ∈ range (A + 1) ×ˢ range h := by
      intro u hu
      simp only [hS₂, mem_filter, mem_range] at hu
      obtain ⟨huq, hne⟩ := hu
      simp only [mem_product, mem_range]
      have hmod := Nat.mod_lt u (show 0 < Q by omega)
      have e1 := Nat.div_add_mod u Q
      refine ⟨?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega)]
        calc u < q a (L' + 1) := huq
          _ ≤ (A + 1) * Q := hqQ
      · by_contra hge
        push Not at hge
        apply hne
        refine Nat.div_eq_of_lt_le ?_ ?_
        · have : u / Q * Q ≤ u := Nat.div_mul_le_self u Q
          omega
        · rw [add_mul, one_mul]
          have : u / Q * Q = Q * (u / Q) := mul_comm _ _
          omega
    calc S₂.card ≤ (range (A + 1) ×ˢ range h).card := card_le_card_of_injOn _ hmaps hmap
      _ = (A + 1) * h := by rw [card_product, card_range, card_range]
  calc (rooBad a (L' + 1) h).card ≤ (S₁ ∪ S₂).card := card_le_card hsub
    _ ≤ S₁.card + S₂.card := card_union_le _ _
    _ ≤ h + (A + 1) * h := add_le_add hc1 hc2
    _ ≤ (A + 3) * h := by nlinarith

/-! ### The cell index on the circle -/

theorem roo_inCell_add_int (h u : ℕ) (x : ℝ) (n : ℤ) :
    inCell a h u (x + n) ↔ inCell a h u x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - n, by convert hk using 1; push_cast; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + n, by convert hk using 1; push_cast; ring⟩

/-- The level-`h` cell index is `1`-periodic. -/
theorem roo_cellIndex_add_int (hb : Bounded a A) (h : ℕ) (x : ℝ) (n : ℤ) :
    cellIndex a h (x + n) = cellIndex a h x := by
  obtain ⟨h1, h2⟩ := cost_cellIndex_spec hb h x
  exact cost_cellIndex_eq hb h1 ((roo_inCell_add_int h _ x n).2 h2)

/-- `α v` reads the prefix rank of `v` (c:ostrowski-detection). -/
theorem roo_cellIndex_alpha (hb : Bounded a A) (L v : ℕ) :
    cellIndex a L (alpha a * v) = prefixVal a L v :=
  cost_cellIndex_eq hb (cost_prefixVal_lt hb L v) (cost_reads hb v L)

/-- The left endpoints `{αu + Jleft_{L, c(u)}}` of the level-`L` cells. -/
def rooLeft (a : ℕ → ℕ) (L : ℕ) : Finset ℝ :=
  (range (q a L)).image fun u => Int.fract (alpha a * u + Jleft a L (cflag a L u))

theorem roo_left_card (L : ℕ) : (rooLeft a L).card ≤ q a L :=
  card_image_le.trans (by rw [card_range])

theorem roo_Jlen (hb : Bounded a A) (L u : ℕ) :
    Jright a L (cflag a L u) - Jleft a L (cflag a L u) ≤ 1 :=
  cost_Jlen_le_one hb L (cost_cflag_le L u) (fun hL => by subst hL; exact cost_cflag_zero u)

/-- Paper: c:ostrowski-arcs. The cell index is constant on `[x, y]` if no left endpoint of a
cell (modulo `1`) lies in `(x, y]`. -/
theorem roo_cellIndex_const (hb : Bounded a A) (L : ℕ) {x y : ℝ} (hxy : x ≤ y)
    (hno : ∀ b ∈ rooLeft a L, ∀ n : ℤ, ¬ (x < b + n ∧ b + n ≤ y)) :
    cellIndex a L x = cellIndex a L y := by
  obtain ⟨hu, n₀, hn₀⟩ := cost_cellIndex_spec hb L x
  generalize hudef : cellIndex a L x = u at hu hn₀
  rw [J, Set.mem_Ico] at hn₀
  by_cases hyr : y < alpha a * u + Jright a L (cflag a L u) + n₀
  · symm
    refine cost_cellIndex_eq hb hu ⟨n₀, ?_⟩
    rw [J, Set.mem_Ico]
    constructor <;> linarith [hn₀.1]
  · exfalso
    push Not at hyr
    set r := alpha a * u + Jright a L (cflag a L u) + n₀ with hr
    obtain ⟨hu', n', hn'⟩ := cost_cellIndex_spec hb L r
    generalize hu'def : cellIndex a L r = u' at hu' hn'
    rw [J, Set.mem_Ico] at hn'
    have hlx : alpha a * u' + Jleft a L (cflag a L u') + n' ≤ x := by
      by_contra hlt
      push Not at hlt
      have hmem : Int.fract (alpha a * u' + Jleft a L (cflag a L u')) ∈ rooLeft a L :=
        mem_image.2 ⟨u', mem_range.2 hu', rfl⟩
      have heq : Int.fract (alpha a * u' + Jleft a L (cflag a L u')) +
          ((⌊alpha a * u' + Jleft a L (cflag a L u')⌋ + n' : ℤ) : ℝ) =
            alpha a * u' + Jleft a L (cflag a L u') + n' := by
        rw [Int.fract]; push_cast; ring
      refine hno _ hmem (⌊alpha a * u' + Jleft a L (cflag a L u')⌋ + n') ⟨?_, ?_⟩
      · rw [heq]; exact hlt
      · rw [heq]; linarith [hn'.1]
    have hxr : x < r := by linarith [hn₀.2]
    have hx' : inCell a L u' x := ⟨n', by
      rw [J, Set.mem_Ico]; constructor <;> linarith [hn'.2]⟩
    have huu : u' = u := by
      rw [← hudef]; exact (cost_cellIndex_eq hb hu' hx').symm
    subst huu
    have hlen := roo_Jlen hb L u'
    have hm := cost_int_unique hlen (s := x - alpha a * u' - n₀) (s' := x - alpha a * u' - n')
      ⟨hn₀.1, hn₀.2⟩ ⟨by linarith, by linarith [hn'.2]⟩ (m := n' - n₀) (by push_cast; ring)
    have hnn : n' = n₀ := by omega
    subst hnn
    linarith [hn'.2]

/-! ### The arc reading `x ↦ cellIndex_L(d x)` -/

/-- The break points `(b + j)/d` (`b` a left endpoint, `j < d`) of `x ↦ cellIndex_L(d x)`. -/
def rooFb (a : ℕ → ℕ) (L d : ℕ) : Finset ℝ :=
  (rooLeft a L ×ˢ range d).image fun p => (p.1 + p.2) / d

theorem roo_fb_card (L d : ℕ) : (rooFb a L d).card ≤ q a L * d := by
  unfold rooFb
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_right _ (roo_left_card L)

theorem roo_g_per (hb : Bounded a A) (L d : ℕ) (x : ℝ) :
    ((cellIndex a L ((d : ℝ) * (x + 1)) : ℕ) : ℤ) = cellIndex a L ((d : ℝ) * x) := by
  have : (d : ℝ) * (x + 1) = (d : ℝ) * x + ((d : ℤ) : ℝ) := by push_cast; ring
  rw [this, roo_cellIndex_add_int hb]

theorem roo_g_const (hb : Bounded a A) (L : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → (∀ b ∈ rooFb a L d, ¬ (x < b ∧ b ≤ y)) →
      ((cellIndex a L ((d : ℝ) * x) : ℕ) : ℤ) = cellIndex a L ((d : ℝ) * y) := by
  intro x y hx hxy hy hno
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  congr 1
  refine roo_cellIndex_const hb L (mul_le_mul_of_nonneg_left hxy hdR.le) fun b hbm n hbn => ?_
  obtain ⟨u, -, rfl⟩ := mem_image.1 hbm
  set b := Int.fract (alpha a * u + Jleft a L (cflag a L u)) with hbdef
  have hb0 : 0 ≤ b := Int.fract_nonneg _
  have hb1 : b < 1 := Int.fract_lt_one _
  have hdx : 0 ≤ (d : ℝ) * x := by positivity
  have hdy : (d : ℝ) * y < d := by nlinarith
  have hn0 : 0 ≤ n := by
    have : (-1 : ℝ) < n := by linarith [hbn.1]
    have : (-1 : ℤ) < n := by exact_mod_cast this
    omega
  have hnd : n < d := by
    have : (n : ℝ) < d := by linarith [hbn.2]
    exact_mod_cast this
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
    exact_mod_cast this
  refine hno ((b + n) / d) (mem_image.2 ⟨(b, n.toNat), mem_product.2 ⟨hbm, mem_range.2 (by omega)⟩,
    by simp only [hcast]⟩) ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hdR]; linarith [hbn.1]
  · rw [div_le_iff₀ hdR]; linarith [hbn.2]

/-- Paper: c:residue-orbits (proof): `t ↦ cellIndex_L(d t)` on the one-dimensional cube is
constant off at most `7(d q_L + 1)` hyperplanes. -/
theorem roo_cell_piecewise (hb : Bounded a A) (L : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ F : Finset ((Fin 1 → ℝ) × ℝ), (F.card : ℝ) ≤ ((q a L * d : ℕ) + 1) * 7 ∧
      (∀ p ∈ F, p.1 ≠ 0) ∧ ∀ t ∈ cTermCube (Fin 1), ∀ t' ∈ cTermCube (Fin 1),
        (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
          SignType.sign (∑ k, p.1 k * t' k + p.2)) →
        cellIndex a L ((d : ℝ) * t 0) = cellIndex a L ((d : ℝ) * t' 0) := by
  obtain ⟨F, hFc, hF0, hF⟩ := costr_arc_affine (g := fun x => ((cellIndex a L ((d : ℝ) * x) : ℕ) : ℤ))
    (roo_g_per hb L d) (rooFb a L d) (roo_g_const hb L hd) (fun _ : Fin 1 => (1 : ℤ)) 0
  refine ⟨F, hFc.trans ?_, hF0, fun t ht t' ht' hs => ?_⟩
  · have h1 : ((rooFb a L d).card : ℝ) ≤ ((q a L * d : ℕ) : ℝ) := by
      exact_mod_cast roo_fb_card L d
    simp only [Int.natAbs_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Nat.cast_one]
    nlinarith
  · have := hF t ht t' ht' hs
    simp only [Fin.sum_univ_one, Int.cast_one, one_mul, zero_add] at this
    exact_mod_cast this

/-- Functions of two piecewise constant quantities are piecewise constant. -/
theorem roo_pw_comb {ι : Type} [Fintype ι] {α₁ α₂ : Type} {φ₁ : (ι → ℝ) → α₁}
    {φ₂ : (ι → ℝ) → α₂} (F₁ F₂ : Finset ((ι → ℝ) × ℝ)) (h01 : ∀ p ∈ F₁, p.1 ≠ 0)
    (h02 : ∀ p ∈ F₂, p.1 ≠ 0)
    (h1 : ∀ t ∈ cTermCube ι, ∀ t' ∈ cTermCube ι, (∀ p ∈ F₁, SignType.sign (∑ k, p.1 k * t k + p.2) =
      SignType.sign (∑ k, p.1 k * t' k + p.2)) → φ₁ t = φ₁ t')
    (h2 : ∀ t ∈ cTermCube ι, ∀ t' ∈ cTermCube ι, (∀ p ∈ F₂, SignType.sign (∑ k, p.1 k * t k + p.2) =
      SignType.sign (∑ k, p.1 k * t' k + p.2)) → φ₂ t = φ₂ t')
    (Ψ : α₁ → α₂ → ℂ) :
    CTermPiecewise (fun t => Ψ (φ₁ t) (φ₂ t)) ((F₁.card : ℝ) + F₂.card) := by
  classical
  refine ⟨F₁ ∪ F₂, ?_, fun p hp => ?_, fun t ht t' ht' hs => ?_⟩
  · exact_mod_cast card_union_le F₁ F₂
  · rcases mem_union.1 hp with h | h
    · exact h01 p h
    · exact h02 p h
  · simp only
    rw [h1 t ht t' ht' fun p hp => hs p (mem_union_left _ hp),
      h2 t ht t' ht' fun p hp => hs p (mem_union_right _ hp)]

/-! ### The Haar measure of the bad cells -/

open Classical in
/-- Paper: c:residue-orbits (proof), "Their circle measure is `O(q_L^{-1})` by
(c:ostrowski-arcs)". -/
theorem roo_haar_bad (hb : Bounded a A) (L h : ℕ) :
    ‖cTermHaar (fun t : Fin 1 → ℝ => if cellIndex a L (t 0) ∈ rooBad a L h then (1 : ℂ) else 0)‖ ≤
      6 * (rooBad a L h).card / q a L := by
  set E : Set (Fin 1 → ℝ) := {t | cellIndex a L (t 0) ∈ rooBad a L h} with hE
  have hfE : (fun t : Fin 1 → ℝ => if cellIndex a L (t 0) ∈ rooBad a L h then (1 : ℂ) else 0) =
      fun t => if t ∈ E then (1 : ℂ) else 0 := rfl
  obtain ⟨F, hFc, hF0, hF⟩ := roo_cell_piecewise hb L (d := 1) one_pos
  have hpw : CTermPiecewise (fun t => if t ∈ E then (1 : ℂ) else 0) (F.card) := by
    refine ⟨F, le_rfl, hF0, fun t ht t' ht' hs => ?_⟩
    have := hF t ht t' ht' hs
    simp only [Nat.cast_one, one_mul] at this
    simp only [hE, Set.mem_ofPred_eq, this]
  rw [hfE, rg_haar_indicator E hpw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  set Bset := fun (u : ℕ) (n : ℤ) => Set.univ.pi fun _ : Fin 1 =>
    Set.Ico (alpha a * u + Jleft a L (cflag a L u) + n) (alpha a * u + Jright a L (cflag a L u) + n)
  set Nset := fun u : ℕ => Icc (⌊-(alpha a * u)⌋) (⌊-(alpha a * u)⌋ + 2)
  have hsub : {t | t ∈ cTermCube (Fin 1) ∧ t ∈ E} ⊆
      ⋃ u ∈ rooBad a L h, ⋃ n ∈ Nset u, Bset u n := by
    rintro t ⟨ht, htE⟩
    have ht0 := ht 0 (Set.mem_univ _)
    rw [Set.mem_Ico] at ht0
    obtain ⟨-, n, hn⟩ := cost_cellIndex_spec hb L (t 0)
    have hJ0 := cost_zero_mem_J hb L (cost_cflag_le (a := a) L (cellIndex a L (t 0)))
    rw [J, Set.mem_Ico] at hn hJ0
    have hlen := roo_Jlen hb L (cellIndex a L (t 0))
    simp only [Set.mem_iUnion]
    refine ⟨cellIndex a L (t 0), htE, n, ?_, ?_⟩
    · set f₀ := ⌊-(alpha a * (cellIndex a L (t 0) : ℕ))⌋ with hf₀
      have h1 := Int.floor_le (-(alpha a * (cellIndex a L (t 0) : ℕ)))
      have h2 := Int.lt_floor_add_one (-(alpha a * (cellIndex a L (t 0) : ℕ)))
      have l1 : ((f₀ : ℤ) : ℝ) - 1 < n := by linarith [hn.2]
      have l2 : (n : ℝ) < f₀ + 3 := by linarith [hn.1]
      have l1' : f₀ - 1 < n := by exact_mod_cast l1
      have l2' : n < f₀ + 3 := by exact_mod_cast l2
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro i _
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [Set.mem_Ico]
      constructor <;> linarith [hn.1, hn.2]
  have hvolB : ∀ u n, volume (Bset u n) =
      ENNReal.ofReal (Jright a L (cflag a L u) - Jleft a L (cflag a L u)) := by
    intro u n
    simp only [Bset]
    rw [Real.volume_pi_Ico]
    simp only [Fin.prod_univ_one]
    congr 1
    ring
  have hJle : ∀ u, Jright a L (cflag a L u) - Jleft a L (cflag a L u) ≤ 2 / q a L := by
    intro u
    have h := (cost_J_length hb L u).2
    rwa [J, Real.volume_Ico, ENNReal.toReal_ofReal (by
      have := cost_zero_mem_J hb L (cost_cflag_le (a := a) L u)
      rw [J, Set.mem_Ico] at this
      linarith)] at h
  have hJ0 : ∀ u, 0 ≤ Jright a L (cflag a L u) - Jleft a L (cflag a L u) := by
    intro u
    have := cost_zero_mem_J hb L (cost_cflag_le (a := a) L u)
    rw [J, Set.mem_Ico] at this
    linarith
  have hmeas : volume {t | t ∈ cTermCube (Fin 1) ∧ t ∈ E} ≤
      ∑ u ∈ rooBad a L h, ∑ n ∈ Nset u,
        ENNReal.ofReal (Jright a L (cflag a L u) - Jleft a L (cflag a L u)) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine sum_le_sum fun u _ => (measure_biUnion_finset_le _ _).trans ?_
    exact le_of_eq (sum_congr rfl fun n _ => hvolB u n)
  have hfin : ∑ u ∈ rooBad a L h, ∑ n ∈ Nset u,
      ENNReal.ofReal (Jright a L (cflag a L u) - Jleft a L (cflag a L u)) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun u _ => ENNReal.sum_ne_top.2 fun n _ => ENNReal.ofReal_ne_top
  have hNc : ∀ u, (Nset u).card = 3 := by
    intro u
    simp only [Nset, Int.card_Icc]
    omega
  calc (volume {t | t ∈ cTermCube (Fin 1) ∧ t ∈ E}).toReal
      ≤ (∑ u ∈ rooBad a L h, ∑ n ∈ Nset u,
          ENNReal.ofReal (Jright a L (cflag a L u) - Jleft a L (cflag a L u))).toReal :=
        ENNReal.toReal_mono hfin hmeas
    _ = ∑ u ∈ rooBad a L h, ∑ n ∈ Nset u,
          (Jright a L (cflag a L u) - Jleft a L (cflag a L u)) := by
        rw [ENNReal.toReal_sum fun u _ => ENNReal.sum_ne_top.2 fun n _ => ENNReal.ofReal_ne_top]
        refine sum_congr rfl fun u _ => ?_
        rw [ENNReal.toReal_sum fun n _ => ENNReal.ofReal_ne_top]
        exact sum_congr rfl fun n _ => ENNReal.toReal_ofReal (hJ0 u)
    _ ≤ ∑ _u ∈ rooBad a L h, ∑ _n ∈ Nset _u, 2 / (q a L : ℝ) :=
        sum_le_sum fun u _ => sum_le_sum fun n _ => hJle u
    _ = 6 * (rooBad a L h).card / q a L := by
        simp only [sum_const, hNc, nsmul_eq_mul]
        push_cast
        ring

end GelfondSarnak.PisotResidues
