import GelfondSarnak.PisotNumeration.COstArcs

/-!
# Ostrowski circle cells: partition, refinement, reading, floor identity

Paper: c:ostrowski-detection, c:ostrowski-arcs, c:ostrowski-floor.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- Allowed digits: `d_h(v) + c ≤ a_{h+1}` for the flag `c` of the prefix of `v` below `h`. -/
lemma cost_allowed (hb : Bounded a A) (h v : ℕ) :
    digit a h v + cflag a h (prefixVal a h v) ≤ a (h + 1) := by
  obtain ⟨h0, hj⟩ := cost_digit_adm hb v
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · rw [cost_cflag_zero]; simp only at h0; show digit a 0 v + 1 ≤ a 1; omega
  · obtain ⟨hle, hmax⟩ := hj h hpos
    simp only at hle hmax
    simp only [cflag, show h ≠ 0 by omega, ite_false, cost_digit_prefixVal hb,
      show h - 1 < h by omega, ite_true]
    split_ifs with hd
    · omega
    · rcases Nat.lt_or_ge (digit a h v) (a (h + 1)) with hlt | hge
      · omega
      · exact absurd (hmax (le_antisymm hle hge)) hd

lemma cost_cflag_prefix_succ (hb : Bounded a A) (h v : ℕ) :
    cflag a (h + 1) (prefixVal a (h + 1) v) = nzFlag (digit a h v) := by
  rw [cost_cflag_succ, cost_digit_prefixVal hb, ite_eq_left (by omega)]

/-- Extending a word on `[0,h)` of value `u` by an allowed digit `l`. -/
lemma cost_extend (hb : Bounded a A) {h u l : ℕ} (hu : u < q a h)
    (hl : l + cflag a h u ≤ a (h + 1)) :
    u + l * q a h < q a (h + 1) ∧ prefixVal a h (u + l * q a h) = u ∧
      digit a h (u + l * q a h) = l := by
  set d : ℕ → ℕ := Function.update (fun j => digit a j u) h l with hd
  have hadm : Admissible a d := by
    obtain ⟨hu0, huj⟩ := cost_digit_adm hb u
    refine ⟨?_, fun j hj => ?_⟩
    · by_cases h0 : h = 0
      · subst h0; rw [hd, Function.update_self]; rw [cost_cflag_zero] at hl
        simp only [zero_add] at hl; omega
      · rw [hd, Function.update_of_ne (Ne.symm h0)]; exact hu0
    · by_cases hjh : j = h
      · subst hjh
        rw [hd, Function.update_self]
        refine ⟨by omega, fun hla => ?_⟩
        have hc : cflag a j u = 0 := by omega
        have hj0 : j ≠ 0 := by omega
        unfold cflag at hc
        rw [ite_eq_right hj0] at hc
        split_ifs at hc with hdig
        rw [Function.update_of_ne (by omega)]; exact hdig
      · rw [hd, Function.update_of_ne hjh]
        obtain ⟨h1, h2⟩ := huj j hj
        refine ⟨h1, fun hja => ?_⟩
        by_cases hj1 : j - 1 = h
        · exfalso
          have : digit a j u = 0 := cost_digit_ge hb hu (by omega)
          rw [this] at hja; have := hb.pos (j + 1) (by omega); omega
        · rw [Function.update_of_ne hj1]; exact h2 hja
  have hsupp : SupportedBelow d (h + 1) := by
    intro j hj
    rw [hd, Function.update_of_ne (by omega)]
    exact cost_digit_ge hb hu (by omega)
  have hval : value a d (h + 1) = u + l * q a h := by
    rw [cost_value_succ, hd, Function.update_self]
    congr 1
    rw [cost_value_congr h (d' := fun j => digit a j u)
      (fun j hj => Function.update_of_ne (by omega) _ _)]
    exact cost_value_digit hb hu
  have huniq := cost_digit_unique hb hadm hsupp
  rw [hval] at huniq
  refine ⟨hval ▸ cost_value_lt hb hadm (h + 1), ?_, ?_⟩
  · unfold prefixVal
    rw [huniq, cost_value_congr h (d' := fun j => digit a j u)
      (fun j hj => by rw [hd, Function.update_of_ne (by omega)])]
    exact cost_value_digit hb hu
  · have := congrFun huniq h
    rw [hd, Function.update_self] at this; exact this

/-- Splitting a word on `[0, h+1)`. -/
lemma cost_split (hb : Bounded a A) {h u : ℕ} (hu : u < q a (h + 1)) :
    u = prefixVal a h u + digit a h u * q a h := by
  rw [← cost_prefixVal_succ, cost_prefixVal_of_lt hb hu]

/-- Integer translates: two points of a half-open interval of length `≤ 1` differing by an
integer are equal. -/
lemma cost_int_unique {L R s s' : ℝ} (hRL : R - L ≤ 1) (hs : s ∈ Set.Ico L R)
    (hs' : s' ∈ Set.Ico L R) {m : ℤ} (hm : s - s' = m) : m = 0 := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h1', h2'⟩ := hs'
  have hlt : (m : ℝ) < 1 := by linarith
  have hgt : (-1 : ℝ) < m := by linarith
  have : m < 1 := by exact_mod_cast hlt
  have : -1 < m := by exact_mod_cast hgt
  omega

lemma cost_J_len (hb : Bounded a A) (h u : ℕ) :
    Jright a h (cflag a h u) - Jleft a h (cflag a h u) ≤ 1 :=
  cost_Jlen_le_one hb h (cost_cflag_le h u) (fun h0 => by subst h0; rfl)

/-- Refinement with explicit integers. -/
lemma cost_refine_int (hb : Bounded a A) {h u : ℕ} (hu : u < q a (h + 1)) {x : ℝ} {n : ℤ}
    (hx : x - alpha a * u - n ∈ J a (h + 1) (cflag a (h + 1) u)) :
    x - alpha a * (prefixVal a h u) - (n + digit a h u * p a h) ∈
      J a h (cflag a h (prefixVal a h u)) := by
  have hsplit := cost_split hb hu
  have hall := cost_allowed hb h u
  rw [cost_cflag_succ] at hx
  have := cost_J_sub hb (c := cflag a h (prefixVal a h u)) hall hx
  have hu' : (u : ℝ) = prefixVal a h u + digit a h u * q a h := by exact_mod_cast hsplit
  convert this using 1
  rw [hu']; unfold e; ring

/-- Paper: c:ostrowski-detection. The cells refine each other. -/
theorem cost_refine (hb : Bounded a A) {h u : ℕ} (hu : u < q a (h + 1)) {x : ℝ}
    (hx : inCell a (h + 1) u x) : inCell a h (prefixVal a h u) x := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n + digit a h u * p a h, by have := cost_refine_int hb hu hn; push_cast; exact this⟩

/-- Paper: c:ostrowski-detection. The level-`h` cells partition the circle. -/
theorem cost_partition (hb : Bounded a A) : ∀ (h : ℕ) (x : ℝ), ∃! u, u < q a h ∧ inCell a h u x
  | 0, x => by
    refine ⟨0, ⟨by simp, ⌊x + alpha a⌋, ?_⟩, fun u hu => by simpa using hu.1⟩
    rw [cost_cflag_zero, cost_J_even (⟨0, rfl⟩ : Even 0), cost_alpha_eq_t0]
    simp only [tPrev_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    constructor
    · have := Int.floor_le (x + alpha a); linarith
    · have := Int.lt_floor_add_one (x + alpha a); linarith
  | h + 1, x => by
    obtain ⟨u, ⟨hu, n, hn⟩, huniq⟩ := cost_partition hb h x
    obtain ⟨l, hl, hsl⟩ := cost_J_cover hb (cost_cflag_le h u) hn
    obtain ⟨hu', hpre, hdig⟩ := cost_extend hb hu hl
    refine ⟨u + l * q a h, ⟨hu', n - l * p a h, ?_⟩, fun u'' hu'' => ?_⟩
    · rw [cost_cflag_succ, hdig]
      convert hsl using 1
      unfold e; push_cast; ring
    · obtain ⟨hu''q, n'', hn''⟩ := hu''
      have href := cost_refine_int hb hu''q hn''
      have hu0 : prefixVal a h u'' = u :=
        huniq _ ⟨cost_prefixVal_lt hb h u'', ⟨n'' + digit a h u'' * p a h, by push_cast; exact href⟩⟩
      rw [hu0] at href
      have hint := cost_int_unique (cost_J_len hb h u) hn href
        (m := n'' + digit a h u'' * p a h - n) (by push_cast; ring)
      have hl' : digit a h u'' = l := by
        refine cost_J_unique hb (s := x - alpha a * u - n) ?_ hsl
        rw [cost_cflag_succ] at hn''
        have hsplit := cost_split hb hu''q
        rw [hu0] at hsplit
        have hu'' : (u'' : ℝ) = u + digit a h u'' * q a h := by exact_mod_cast hsplit
        have hn2 : (n : ℝ) = n'' + digit a h u'' * p a h := by
          have : (n'' : ℤ) + digit a h u'' * p a h = n := by linarith
          exact_mod_cast this.symm
        convert hn'' using 1
        rw [hu'', hn2]; unfold e; ring
      rw [cost_split hb hu''q, hu0, hl']

lemma cost_cellIndex_eq (hb : Bounded a A) {h u : ℕ} {x : ℝ} (hu : u < q a h)
    (hx : inCell a h u x) : cellIndex a h x = u := by
  classical
  have hex : ∃ u, u < q a h ∧ inCell a h u x := ⟨u, hu, hx⟩
  unfold cellIndex
  rw [dite_eq_left hex]
  obtain ⟨u₀, -, huniq⟩ := cost_partition hb h x
  have h1 := huniq _ (Nat.find_spec hex)
  have h2 := huniq _ ⟨hu, hx⟩
  convert h1.trans h2.symm

lemma cost_cellIndex_spec (hb : Bounded a A) (h : ℕ) (x : ℝ) :
    cellIndex a h x < q a h ∧ inCell a h (cellIndex a h x) x := by
  obtain ⟨u, hu, -⟩ := cost_partition hb h x
  rw [cost_cellIndex_eq hb hu.1 hu.2]; exact hu

/-- The tail `∑_{h ≤ i < H} d_i(v) e_i` lies in the arc of the prefix of `v` below `h`. -/
lemma cost_tail (hb : Bounded a A) {v H : ℕ} (hv : v < q a H) :
    ∀ k h, h + k = H →
      (∑ i ∈ Ico h H, (digit a i v : ℝ) * e a i) ∈ J a h (cflag a h (prefixVal a h v)) := by
  intro k
  induction k with
  | zero =>
    intro h hh
    simp only [add_zero] at hh; subst hh
    simp only [Ico_self, sum_empty]
    exact cost_zero_mem_J hb _ (cost_cflag_le _ _)
  | succ k ih =>
    intro h hh
    have ih' := ih (h + 1) (by omega)
    rw [cost_cflag_prefix_succ hb] at ih'
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    exact cost_J_sub hb (cost_allowed hb h v) ih'

lemma cost_value_split (hb : Bounded a A) {v H h : ℕ} (hv : v < q a H) (hh : h ≤ H) :
    (v : ℝ) = prefixVal a h v + ∑ i ∈ Ico h H, (digit a i v : ℝ) * q a i := by
  have h1 := cost_value_digit hb hv
  unfold value at h1
  unfold prefixVal value
  rw [← sum_range_add_sum_Ico _ hh] at h1
  exact_mod_cast h1.symm

/-- Paper: c:ostrowski-detection. `α v` lies in the cell of every prefix of `v`. -/
theorem cost_reads (hb : Bounded a A) (v h : ℕ) : inCell a h (prefixVal a h v) (alpha a * v) := by
  set H := max h (v + 1)
  have hv : v < q a H := Nat.lt_of_lt_of_le (cost_lt_q_succ hb v) (cost_q_mono hb (le_max_right _ _))
  have hh : h ≤ H := le_max_left _ _
  refine ⟨∑ i ∈ Ico h H, (digit a i v * p a i : ℤ), ?_⟩
  have htail := cost_tail hb hv (H - h) h (by omega)
  convert htail using 1
  have e1 : ((∑ i ∈ Ico h H, (digit a i v * p a i : ℤ) : ℤ) : ℝ) =
      ∑ i ∈ Ico h H, (digit a i v : ℝ) * p a i := by push_cast; rfl
  rw [e1, cost_value_split hb hv hh, mul_add, mul_sum, add_sub_cancel_left, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold e; ring

theorem cost_circDigit_alpha (hb : Bounded a A) (v i : ℕ) :
    circDigit a i (alpha a * v) = digit a i v := by
  unfold circDigit
  rw [cost_cellIndex_eq hb (cost_prefixVal_lt hb (i + 1) v) (cost_reads hb v (i + 1)),
    cost_digit_prefixVal hb, ite_eq_left (by omega)]

/-- Paper: c:ostrowski-floor. `∑_i d_i(v) p_i = ⌊α(v+1)⌋`. -/
theorem cost_floor (hb : Bounded a A) (v : ℕ) :
    ((∑ i ∈ range (v + 1), digit a i v * p a i : ℕ) : ℤ) = ⌊alpha a * ((v : ℝ) + 1)⌋ := by
  have hv := cost_lt_q_succ hb v
  have htail := cost_tail hb hv (v + 1) 0 (by omega)
  rw [cost_cflag_zero, cost_J_even (⟨0, rfl⟩ : Even 0), cost_alpha_eq_t0] at htail
  simp only [tPrev_zero, Nat.cast_one, one_mul] at htail
  have hval := cost_value_split hb hv (Nat.zero_le (v + 1))
  simp only [prefixVal, value, range_zero, sum_empty, Nat.cast_zero, zero_add] at hval
  rw [← range_eq_Ico] at htail hval
  have hS : (∑ i ∈ range (v + 1), (digit a i v : ℝ) * e a i) =
      alpha a * v - ((∑ i ∈ range (v + 1), digit a i v * p a i : ℕ) : ℝ) := by
    rw [hval, mul_sum]; push_cast; rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => by unfold e; ring
  rw [hS] at htail
  obtain ⟨h1, h2⟩ := htail
  push_cast at h1 h2
  symm; rw [Int.floor_eq_iff]; push_cast
  constructor <;> linarith

/-- Paper: c:ostrowski-detection. Cell lengths `|J_{h,c}| ∈ [1/(2q_h), 2/q_h]`. -/
theorem cost_J_length (hb : Bounded a A) (h u : ℕ) :
    1 / (2 * (q a h : ℝ)) ≤ (MeasureTheory.volume (J a h (cflag a h u))).toReal ∧
      (MeasureTheory.volume (J a h (cflag a h u))).toReal ≤ 2 / (q a h : ℝ) := by
  have hc1 : (cflag a h u : ℝ) ≤ 1 := by exact_mod_cast cost_cflag_le h u
  have hc0 : (0 : ℝ) ≤ cflag a h u := Nat.cast_nonneg _
  have ht := cost_t_pos hb h
  have hlen := cost_Jright_sub_Jleft (a := a) h (cflag a h u)
  have hnn : 0 ≤ Jright a h (cflag a h u) - Jleft a h (cflag a h u) := by
    rw [hlen]; have := cost_tPrev_pos hb h; nlinarith
  rw [J, Real.volume_Ico, ENNReal.toReal_ofReal hnn, hlen]
  have h1 := cost_tPrev_ge hb h
  have h2 := cost_tPrev_le hb h
  have h3 := cost_t_le_inv_q hb h
  constructor
  · nlinarith
  · have : (2 : ℝ) / q a h = 1 / q a h + 1 / q a h := by ring
    rw [this]; nlinarith

end GelfondSarnak.PisotNumeration.COst
