import GelfondSarnak.PisotNumeration.COstDigits

/-!
# Ostrowski arcs `J_{h,c}`: subdivision

Paper: c:ostrowski-arcs. In orientation `(-1)^h`, digit zero gives `[-t_h, t_{h+1}]` and digit
`l > 0` gives `[(l-1)t_h + t_{h+1}, l t_h + t_{h+1}]`, up to `l = a_{h+1} - c`; these intervals
concatenate. Here: `J_{h,c} = ⨆_l (l e_h + J_{h+1, 1_{l ≠ 0}})` as a disjoint union of
half-open intervals (`cost_J_sub`, `cost_J_cover`, `cost_J_unique`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- The flag `1_{l ≠ 0}`. -/
def nzFlag (l : ℕ) : ℕ := if l = 0 then 0 else 1

lemma cost_nzFlag_le (l : ℕ) : nzFlag l ≤ 1 := by unfold nzFlag; split_ifs <;> omega

lemma cost_nzFlag_pos {l : ℕ} (hl : l ≠ 0) : nzFlag l = 1 := by simp [nzFlag, hl]

lemma cost_cflag_le (h u : ℕ) : cflag a h u ≤ 1 := by unfold cflag; split_ifs <;> omega

lemma cost_cflag_succ (h u : ℕ) : cflag a (h + 1) u = nzFlag (digit a h u) := by
  simp [cflag, nzFlag]

lemma cost_e_even {h : ℕ} (he : Even h) : e a h = t a h := by
  rw [cost_e_eq_sign, he.neg_one_pow, one_mul]

lemma cost_e_odd {h : ℕ} (ho : Odd h) : e a h = -t a h := by
  rw [cost_e_eq_sign, ho.neg_one_pow, neg_one_mul]

lemma cost_J_even {h : ℕ} (he : Even h) (c : ℕ) :
    J a h c = Set.Ico (-t a h) (tPrev a h - c * t a h) := by
  simp [J, Jleft, Jright, he]

lemma cost_J_odd {h : ℕ} (ho : ¬ Even h) (c : ℕ) :
    J a h c = Set.Ico (-(tPrev a h - c * t a h)) (t a h) := by
  simp [J, Jleft, Jright, ho]

lemma cost_Jright_sub_Jleft (h c : ℕ) :
    Jright a h c - Jleft a h c = tPrev a h + (1 - c) * t a h := by
  unfold Jright Jleft; split_ifs <;> ring

lemma cost_tPrev_le_one (hb : Bounded a A) : ∀ j, tPrev a j ≤ 1
  | 0 => le_rfl
  | j + 1 => le_trans (cost_t_le_tPrev hb j).le (cost_tPrev_le_one hb j)

/-- The arcs have length at most one (at level `0` only `c = 1` occurs). -/
lemma cost_Jlen_le_one (hb : Bounded a A) (h : ℕ) {c : ℕ} (hc : c ≤ 1) (h0 : h = 0 → c = 1) :
    Jright a h c - Jleft a h c ≤ 1 := by
  rw [cost_Jright_sub_Jleft]
  have hc' : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have : (c : ℝ) = 1 := by exact_mod_cast h0 rfl
    simp [this]
  · obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
    simp only [tPrev_succ]
    have h2 := cost_t_rec (a := a) i
    have ha2 : (1 : ℝ) ≤ a (i + 1) := by exact_mod_cast hb.pos _ (by omega)
    have hti := cost_t_pos hb i
    have hti1 := cost_t_pos hb (i + 1)
    have hp := cost_tPrev_le_one hb i
    nlinarith

lemma cost_cflag_zero (u : ℕ) : cflag a 0 u = 1 := rfl

/-- `0` is interior to every arc. -/
lemma cost_zero_mem_J (hb : Bounded a A) (h : ℕ) {c : ℕ} (hc : c ≤ 1) : (0 : ℝ) ∈ J a h c := by
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have ht := cost_t_pos hb h
  have htp := cost_t_le_tPrev hb h
  by_cases he : Even h
  · rw [cost_J_even he]; constructor <;> nlinarith
  · rw [cost_J_odd he]; constructor <;> nlinarith

/-- Paper: c:ostrowski-arcs (inclusion). For an allowed digit `l` (`l + c ≤ a_{h+1}`),
`l e_h + J_{h+1, 1_{l≠0}} ⊆ J_{h,c}`. -/
lemma cost_J_sub (hb : Bounded a A) {h c l : ℕ} (hl : l + c ≤ a (h + 1)) {s : ℝ}
    (hs : s ∈ J a (h + 1) (nzFlag l)) : (l : ℝ) * e a h + s ∈ J a h c := by
  have hlc : ((l : ℝ) + c) * t a h ≤ a (h + 1) * t a h := by
    have : ((l : ℝ) + c) ≤ a (h + 1) := by exact_mod_cast hl
    exact mul_le_mul_of_nonneg_right this (cost_t_pos hb h).le
  have hrec := cost_t_rec (a := a) h
  have ht := cost_t_pos hb h
  have ht1 := cost_t_pos hb (h + 1)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ nzFlag l := Nat.cast_nonneg _
  have hn1 : (nzFlag l : ℝ) ≤ 1 := by exact_mod_cast cost_nzFlag_le l
  by_cases he : Even h
  · have he1 : ¬ Even (h + 1) := Nat.even_add_one.not.mpr (not_not.mpr he)
    rw [cost_J_odd he1, tPrev_succ] at hs
    rw [cost_J_even he, cost_e_even he]
    obtain ⟨hs1, hs2⟩ := hs
    constructor <;> nlinarith
  · have he1 : Even (h + 1) := Nat.even_add_one.mpr he
    rw [cost_J_even he1, tPrev_succ] at hs
    rw [cost_J_odd he, cost_e_odd (Nat.not_even_iff_odd.mp he)]
    obtain ⟨hs1, hs2⟩ := hs
    constructor <;> nlinarith

/-- Paper: c:ostrowski-arcs (disjointness of the subdivision). -/
lemma cost_J_unique (hb : Bounded a A) {h l l' : ℕ} {s : ℝ}
    (hs : s - l * e a h ∈ J a (h + 1) (nzFlag l))
    (hs' : s - l' * e a h ∈ J a (h + 1) (nzFlag l')) : l = l' := by
  have ht := cost_t_pos hb h
  have ht1 := cost_t_pos hb (h + 1)
  wlog hlt : l < l' generalizing l l'
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with h1 | h1
    · exact (this hs' hs h1).symm
    · exact h1.symm
  exfalso
  have hn : nzFlag l' = 1 := cost_nzFlag_pos (by omega)
  have hll : (l : ℝ) + 1 ≤ l' := by exact_mod_cast hlt
  have hn0 : (0 : ℝ) ≤ nzFlag l := Nat.cast_nonneg _
  by_cases he : Even h
  · have he1 : ¬ Even (h + 1) := Nat.even_add_one.not.mpr (not_not.mpr he)
    rw [cost_J_odd he1, tPrev_succ] at hs hs'
    rw [cost_e_even he] at hs hs'
    rw [hn] at hs'
    obtain ⟨_, hs2⟩ := hs
    obtain ⟨hs1', _⟩ := hs'
    push_cast at hs1'
    nlinarith
  · have he1 : Even (h + 1) := Nat.even_add_one.mpr he
    rw [cost_J_even he1, tPrev_succ] at hs hs'
    rw [cost_e_odd (Nat.not_even_iff_odd.mp he)] at hs hs'
    rw [hn] at hs'
    obtain ⟨hs1, _⟩ := hs
    obtain ⟨_, hs2'⟩ := hs'
    push_cast at hs2'
    nlinarith

/-- Paper: c:ostrowski-arcs (covering by the subdivision). -/
lemma cost_J_cover (hb : Bounded a A) {h c : ℕ} (hc : c ≤ 1) {s : ℝ} (hs : s ∈ J a h c) :
    ∃ l, l + c ≤ a (h + 1) ∧ s - l * e a h ∈ J a (h + 1) (nzFlag l) := by
  have ha : 1 ≤ a (h + 1) := hb.pos _ (by omega)
  set L := a (h + 1) - c with hL
  have hLc : ((L : ℕ) : ℝ) = a (h + 1) - c := by rw [hL, Nat.cast_sub (by omega)]
  have hrec := cost_t_rec (a := a) h
  set T := t a h
  set T' := t a (h + 1)
  have ht : 0 < T := cost_t_pos hb h
  have ht1 : 0 < T' := cost_t_pos hb (h + 1)
  have hTop : tPrev a h - c * T = L * T + T' := by rw [hLc, hrec]; ring
  by_cases he : Even h
  · have he1 : ¬ Even (h + 1) := Nat.even_add_one.not.mpr (not_not.mpr he)
    rw [cost_J_even he, hTop] at hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [cost_J_odd he1, tPrev_succ, cost_e_even he]
    by_cases h0 : s < T'
    · refine ⟨0, by omega, ?_, ?_⟩ <;> simp [nzFlag] <;> linarith
    · push Not at h0
      set k := ⌊(s - T') / T⌋₊ with hk
      have hq0 : 0 ≤ (s - T') / T := div_nonneg (by linarith) ht.le
      have hk1 : (k : ℝ) ≤ (s - T') / T := Nat.floor_le hq0
      have hk2 : (s - T') / T < k + 1 := Nat.lt_floor_add_one _
      have hkL : (s - T') / T < L := by rw [div_lt_iff₀ ht]; linarith
      have hkL' : k < L := (Nat.floor_lt hq0).mpr hkL
      rw [le_div_iff₀ ht] at hk1
      rw [div_lt_iff₀ ht] at hk2
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [cost_nzFlag_pos (by omega)]; push_cast; nlinarith
      · push_cast; nlinarith
  · have he1 : Even (h + 1) := Nat.even_add_one.mpr he
    rw [cost_J_odd he, hTop] at hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [cost_J_even he1, tPrev_succ, cost_e_odd (Nat.not_even_iff_odd.mp he)]
    set σ := -s
    by_cases h0 : σ ≤ T'
    · refine ⟨0, by omega, ?_, ?_⟩ <;> simp [nzFlag] <;> linarith
    · push Not at h0
      set k := ⌈(σ - T') / T⌉₊ with hk
      have hq0 : 0 < (σ - T') / T := div_pos (by linarith) ht
      have hk1 : (σ - T') / T ≤ k := Nat.le_ceil _
      have hk2 : (k : ℝ) < (σ - T') / T + 1 := Nat.ceil_lt_add_one hq0.le
      have hkpos : 0 < k := Nat.ceil_pos.mpr hq0
      have hkL : (σ - T') / T ≤ L := by rw [div_le_iff₀ ht]; linarith
      have hkL' : k ≤ L := Nat.ceil_le.mpr hkL
      rw [div_le_iff₀ ht] at hk1
      have hk2' : ((k : ℝ) - 1) * T < σ - T' := by
        have := (lt_div_iff₀ ht).mp (by linarith : (k : ℝ) - 1 < (σ - T') / T); linarith
      refine ⟨k, by omega, ?_, ?_⟩
      · nlinarith
      · rw [cost_nzFlag_pos (by omega)]; push_cast; nlinarith

end GelfondSarnak.PisotNumeration.COst
