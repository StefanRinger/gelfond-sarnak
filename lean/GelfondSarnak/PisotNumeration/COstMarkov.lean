import GelfondSarnak.PisotNumeration.COstBlock
import GelfondSarnak.PisotNumeration.COstStatement

/-!
# Ostrowski digits under Haar measure: the Markov chain

Paper: c:ostrowski-detection. The digits of a Haar random point of `𝕋 = [0,1)` form an
inhomogeneous Markov chain whose state is whether the preceding digit is zero; each allowed
transition has probability at least `p_* = (A+2)^{-6}`, and both states have probability at
least `p_*²` after index three.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Measure of a periodized interval -/

lemma cost_periodic_Ico_eq (c L R : ℝ) (_hLR : L ≤ R) (hR : R - L ≤ 1) :
    {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ, x - c - n ∈ Set.Ico L R} =
      Set.Ico (Int.fract (L + c)) (min (Int.fract (L + c) + (R - L)) 1) ∪
        Set.Ico 0 (max (Int.fract (L + c) + (R - L) - 1) 0) := by
  set f := Int.fract (L + c)
  set n₀ := ⌊L + c⌋
  have hf : L + c = n₀ + f := by simp only [f, n₀]; rw [Int.floor_add_fract]
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union, lt_min_iff, lt_max_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, n, hn1, hn2⟩
    -- `x ∈ [L + c + n, R + c + n)`, `L + c + n = f + (n₀ + n)`
    have hk : n + n₀ = 0 ∨ n + n₀ = -1 := by
      have h1 : ((n + n₀ : ℤ) : ℝ) < 1 := by push_cast; linarith
      have h2 : (-2 : ℝ) < ((n + n₀ : ℤ) : ℝ) := by push_cast; linarith
      have h1' : n + n₀ < 1 := by exact_mod_cast h1
      have h2' : -2 < n + n₀ := by exact_mod_cast h2
      omega
    rcases hk with hk | hk
    · have hn : (n : ℝ) = -n₀ := by exact_mod_cast (show n = -n₀ by omega)
      left; exact ⟨by linarith, by linarith, hx1⟩
    · have hn : (n : ℝ) = -n₀ - 1 := by exact_mod_cast (show n = -n₀ - 1 by omega)
      right; exact ⟨hx0, Or.inl (by linarith)⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩)
    · exact ⟨⟨by linarith, h3⟩, -n₀, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨⟨h1, by linarith⟩, -n₀ - 1, by push_cast; linarith, by push_cast; linarith⟩
    · exact absurd h2 (not_lt.mpr h1)

lemma cost_periodic_Ico_measurable (c L R : ℝ) (hLR : L ≤ R) (hR : R - L ≤ 1) :
    MeasurableSet {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ, x - c - n ∈ Set.Ico L R} := by
  rw [cost_periodic_Ico_eq c L R hLR hR]
  exact measurableSet_Ico.union measurableSet_Ico

lemma cost_periodic_Ico_volume (c L R : ℝ) (hLR : L ≤ R) (hR : R - L ≤ 1) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ, x - c - n ∈ Set.Ico L R} =
      ENNReal.ofReal (R - L) := by
  rw [cost_periodic_Ico_eq c L R hLR hR]
  set f := Int.fract (L + c)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hdisj : Disjoint (Set.Ico f (min (f + (R - L)) 1)) (Set.Ico 0 (max (f + (R - L) - 1) 0)) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, _⟩ ⟨_, hx2⟩
    have : max (f + (R - L) - 1) 0 ≤ f := max_le (by linarith) hf0
    linarith
  rw [measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_add (by
      rcases le_total (f + (R - L)) 1 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith) (by
      rcases le_total (f + (R - L) - 1) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]; linarith)]
  congr 1
  rcases le_total (f + (R - L)) 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-! ### Word events -/

/-- The length `t_{h-1} + (1 - c) t_h` of `J_{h,c}`. -/
def Jlen (a : ℕ → ℕ) (h c : ℕ) : ℝ := tPrev a h + (1 - c) * t a h

lemma cost_wordEvent_iff (hb : Bounded a A) {h u : ℕ} (hu : u < q a h) (x : ℝ) :
    (∀ i < h, circDigit a i x = digit a i u) ↔ inCell a h u x := by
  constructor
  · intro hx
    obtain ⟨hc, hcx⟩ := cost_cellIndex_spec hb h x
    have : cellIndex a h x = u := by
      rw [← cost_value_digit hb hc, ← cost_value_digit hb hu]
      exact cost_value_congr h fun i hi => by rw [← cost_circDigit_eq hb hi, hx i hi]
    rwa [this] at hcx
  · intro hx i hi
    rw [cost_circDigit_eq hb hi, cost_cellIndex_eq hb hu hx]

lemma cost_wordEvent_eq (hb : Bounded a A) {h u : ℕ} (hu : u < q a h) :
    wordEvent a h u = {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ,
      x - alpha a * u - n ∈ Set.Ico (Jleft a h (cflag a h u)) (Jright a h (cflag a h u))} := by
  ext x
  simp only [wordEvent, Set.mem_ofPred_eq]
  rw [cost_wordEvent_iff hb hu]
  rfl

lemma cost_Jlen_eq (h c : ℕ) : Jright a h c - Jleft a h c = Jlen a h c :=
  cost_Jright_sub_Jleft h c

lemma cost_Jleft_le (hb : Bounded a A) (h u : ℕ) :
    Jleft a h (cflag a h u) ≤ Jright a h (cflag a h u) := by
  have := cost_zero_mem_J hb h (cost_cflag_le (a := a) h u)
  exact le_of_lt (lt_of_le_of_lt this.1 this.2)

lemma cost_wordEvent_volume (hb : Bounded a A) {h u : ℕ} (hu : u < q a h) :
    volume (wordEvent a h u) = ENNReal.ofReal (Jlen a h (cflag a h u)) := by
  rw [cost_wordEvent_eq hb hu, cost_periodic_Ico_volume _ _ _ (cost_Jleft_le hb h u)
    (cost_J_len hb h u), cost_Jlen_eq]

lemma cost_wordEvent_measurable (hb : Bounded a A) {h u : ℕ} (hu : u < q a h) :
    MeasurableSet (wordEvent a h u) := by
  rw [cost_wordEvent_eq hb hu]
  exact cost_periodic_Ico_measurable _ _ _ (cost_Jleft_le hb h u) (cost_J_len hb h u)

lemma cost_wordEvent_disjoint (hb : Bounded a A) {h u u' : ℕ} (hu : u < q a h)
    (hu' : u' < q a h) (hne : u ≠ u') : Disjoint (wordEvent a h u) (wordEvent a h u') := by
  rw [Set.disjoint_left]
  rintro x ⟨-, hx⟩ ⟨-, hx'⟩
  rw [cost_wordEvent_iff hb hu] at hx
  rw [cost_wordEvent_iff hb hu'] at hx'
  exact hne ((cost_cellIndex_eq hb hu hx).symm.trans (cost_cellIndex_eq hb hu' hx'))

lemma cost_wordEvent_total (hb : Bounded a A) (h : ℕ) :
    ∑ u ∈ range (q a h), volume (wordEvent a h u) = 1 := by
  have hcover : (⋃ u ∈ range (q a h), wordEvent a h u) = Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, mem_range]
    constructor
    · rintro ⟨u, _, hx, _⟩; exact hx
    · intro hx
      obtain ⟨hc, hcx⟩ := cost_cellIndex_spec hb h x
      exact ⟨_, hc, hx, (cost_wordEvent_iff hb hc x).mpr hcx⟩
  rw [← measure_biUnion_finset (fun u hu u' hu' hne => cost_wordEvent_disjoint hb
    (mem_range.mp hu) (mem_range.mp hu') hne) fun u hu => cost_wordEvent_measurable hb
    (mem_range.mp hu), hcover, Real.volume_Ico]
  simp

lemma cost_Jlen_pos (hb : Bounded a A) (h : ℕ) {c : ℕ} (hc : c ≤ 1) : 0 < Jlen a h c := by
  have h1 := cost_tPrev_pos hb h
  have h2 := cost_t_pos hb h
  have : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  unfold Jlen; nlinarith

lemma cost_Jlen_ge (hb : Bounded a A) (h : ℕ) {c : ℕ} (hc : c ≤ 1) :
    1 / (2 * (q a h : ℝ)) ≤ Jlen a h c := by
  have h1 := cost_tPrev_ge hb h
  have h2 := cost_t_pos hb h
  have : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  unfold Jlen; nlinarith

lemma cost_Jlen_le (hb : Bounded a A) (h c : ℕ) : Jlen a h c ≤ 2 / (q a h : ℝ) := by
  have h1 := cost_tPrev_le hb h
  have h2 := cost_t_le_inv_q hb h
  have h3 := cost_t_pos hb h
  have : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  unfold Jlen
  have : (2 : ℝ) / q a h = 1 / q a h + 1 / q a h := by ring
  nlinarith

/-- The transition probabilities `κ(h, s, l) = |J_{h+1, 1_{l≠0}}| / |J_{h,s}|`. -/
def kappa (a : ℕ → ℕ) (h s l : ℕ) : ℝ := Jlen a (h + 1) (nzFlag l) / Jlen a h s

lemma cost_pStar_le (A : ℕ) : pStar A ≤ 1 / (4 * ((A : ℝ) + 1)) := by
  unfold pStar
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : (4 : ℝ) * (A + 1) ≤ (A + 2) ^ 2 := by nlinarith
  have h2 : ((A : ℝ) + 2) ^ 2 ≤ (A + 2) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

lemma cost_pStar_pos (A : ℕ) : 0 < pStar A := by unfold pStar; positivity

lemma cost_pStar_le_one (A : ℕ) : pStar A ≤ 1 := by
  have := cost_pStar_le A
  have : 1 / (4 * ((A : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ A := Nat.cast_nonneg _; linarith
  linarith

lemma cost_kappa_ge (hb : Bounded a A) (h s l : ℕ) (hs : s ≤ 1) : pStar A ≤ kappa a h s l := by
  refine (cost_pStar_le A).trans ?_
  unfold kappa
  have h1 := cost_Jlen_ge hb (h + 1) (cost_nzFlag_le l)
  have h2 := cost_Jlen_le hb h s
  have h3 := cost_Jlen_pos hb h hs
  have hq := cost_q_pos_real hb h
  have hq1 := cost_q_pos_real hb (h + 1)
  have hqq : (q a (h + 1) : ℝ) ≤ (A + 1) * q a h := by exact_mod_cast cost_q_succ_le hb h
  rw [le_div_iff₀ h3]
  calc 1 / (4 * ((A : ℝ) + 1)) * Jlen a h s ≤ 1 / (4 * ((A : ℝ) + 1)) * (2 / q a h) := by gcongr
    _ ≤ 1 / (2 * (q a (h + 1) : ℝ)) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ _ := h1

/-- One Markov step. -/
lemma cost_markov_step (hb : Bounded a A) {h u : ℕ} (hu : u < q a (h + 1)) :
    volume (wordEvent a (h + 1) u) =
      ENNReal.ofReal (kappa a h (cflag a h (prefixVal a h u)) (digit a h u)) *
        volume (wordEvent a h (prefixVal a h u)) := by
  have hp := cost_prefixVal_lt hb h u
  rw [cost_wordEvent_volume hb hu, cost_wordEvent_volume hb hp, cost_cflag_succ]
  unfold kappa
  have hpos := cost_Jlen_pos hb h (cost_cflag_le (a := a) h (prefixVal a h u))
  rw [← ENNReal.ofReal_mul (div_nonneg (cost_Jlen_pos hb _ (cost_nzFlag_le _)).le hpos.le),
    div_mul_cancel₀ _ hpos.ne']

lemma cost_sum_ge (hb : Bounded a A) {h : ℕ} (f : ℕ → ℕ) (hf : ∀ u < q a h, f u < q a (h + 1))
    (hfi : ∀ u < q a h, ∀ u' < q a h, f u = f u' → u = u')
    (hpre : ∀ u < q a h, prefixVal a h (f u) = u) :
    ENNReal.ofReal (pStar A) ≤ volume (⋃ u ∈ range (q a h), wordEvent a (h + 1) (f u)) := by
  rw [measure_biUnion_finset (fun u hu u' hu' hne => cost_wordEvent_disjoint hb
    (hf u (mem_range.mp hu)) (hf u' (mem_range.mp hu'))
      (fun he => hne (hfi u (mem_range.mp hu) u' (mem_range.mp hu') he)))
    fun u hu => cost_wordEvent_measurable hb (hf u (mem_range.mp hu))]
  calc ENNReal.ofReal (pStar A) = ∑ u ∈ range (q a h), ENNReal.ofReal (pStar A) *
        volume (wordEvent a h u) := by rw [← mul_sum, cost_wordEvent_total hb, mul_one]
    _ ≤ ∑ u ∈ range (q a h), volume (wordEvent a (h + 1) (f u)) := by
        refine sum_le_sum fun u hu => ?_
        rw [cost_markov_step hb (hf u (mem_range.mp hu)), hpre u (mem_range.mp hu)]
        gcongr
        exact cost_kappa_ge hb _ _ _ (cost_cflag_le (a := a) _ _)

/-- Paper: c:ostrowski-detection, the Markov chain of the digits under Haar measure. -/
theorem cost_markov (hb : Bounded a A) :
    volume (wordEvent a 0 0) = 1 ∧
    (∃ κ : ℕ → ℕ → ℕ → ℝ, (∀ h s l, s ≤ 1 → l + s ≤ a (h + 1) → pStar A ≤ κ h s l) ∧
      ∀ h u, u < q a (h + 1) →
        volume (wordEvent a (h + 1) u) =
          ENNReal.ofReal (κ h (cflag a h (prefixVal a h u)) (digit a h u)) *
            volume (wordEvent a h (prefixVal a h u))) ∧
    ∀ h, 3 ≤ h →
      ENNReal.ofReal (pStar A ^ 2) ≤
          volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ circDigit a (h - 1) x = 0} ∧
      ENNReal.ofReal (pStar A ^ 2) ≤
          volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ circDigit a (h - 1) x ≠ 0} := by
  refine ⟨?_, ⟨kappa a, fun h s l hs _ => cost_kappa_ge hb h s l hs,
    fun h u hu => cost_markov_step hb hu⟩, fun h hh => ?_⟩
  · have : wordEvent a 0 0 = Set.Ico (0 : ℝ) 1 := by ext x; simp [wordEvent]
    rw [this, Real.volume_Ico]; simp
  have hp0 := cost_pStar_pos A
  have hp1 := cost_pStar_le_one A
  have hsq : pStar A ^ 2 ≤ pStar A := by nlinarith
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 2 + 1 := ⟨h - 3, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · -- words of length `g + 2` followed by the digit `0`
    refine le_trans (ENNReal.ofReal_le_ofReal hsq) (le_trans (cost_sum_ge hb (h := g + 2)
      (fun u => u) (fun u hu => lt_of_lt_of_le hu (cost_q_mono_succ hb _))
      (fun u _ u' _ he => he) (fun u hu => cost_prefixVal_of_lt hb hu)) (measure_mono ?_))
    intro x hx
    simp only [Set.mem_iUnion, mem_range] at hx
    obtain ⟨u, hu, hx0, hxd⟩ := hx
    refine ⟨hx0, ?_⟩
    rw [hxd (g + 2) (by omega)]
    exact cost_digit_ge hb hu le_rfl
  · -- words of length `g + 1`, then the digit `0`, then the digit `1`
    have hmono1 : q a (g + 1) ≤ q a (g + 2) := cost_q_mono_succ hb _
    have hmono2 : q a (g + 2) ≤ q a (g + 2 + 1) := cost_q_mono_succ hb _
    have hstep : ∀ u < q a (g + 1), u + 1 * q a (g + 2) < q a (g + 2 + 1) ∧
        prefixVal a (g + 2) (u + 1 * q a (g + 2)) = u ∧
          digit a (g + 2) (u + 1 * q a (g + 2)) = 1 := by
      intro u hu
      refine cost_extend hb (lt_of_lt_of_le hu hmono1) ?_
      rw [show g + 2 = g + 1 + 1 by ring, cost_cflag_succ, cost_digit_ge hb hu le_rfl]
      have := hb.pos (g + 1 + 1 + 1) (by omega)
      simp [nzFlag]; omega
    have key : ENNReal.ofReal (pStar A ^ 2) ≤
        volume (⋃ u ∈ range (q a (g + 1)), wordEvent a (g + 2 + 1) (u + 1 * q a (g + 2))) := by
      rw [measure_biUnion_finset (fun u hu u' hu' hne => cost_wordEvent_disjoint hb
        (hstep u (mem_range.mp hu)).1 (hstep u' (mem_range.mp hu')).1
        (fun he => hne (by omega)))
        fun u hu => cost_wordEvent_measurable hb (hstep u (mem_range.mp hu)).1]
      calc ENNReal.ofReal (pStar A ^ 2) = ∑ u ∈ range (q a (g + 1)),
            ENNReal.ofReal (pStar A) * (ENNReal.ofReal (pStar A) * volume (wordEvent a (g + 1) u)) := by
            rw [← mul_sum, ← mul_sum, cost_wordEvent_total hb, mul_one, ← ENNReal.ofReal_mul hp0.le,
              sq]
        _ ≤ ∑ u ∈ range (q a (g + 1)), volume (wordEvent a (g + 2 + 1) (u + 1 * q a (g + 2))) := by
            refine sum_le_sum fun u hu => ?_
            have hu1 := mem_range.mp hu
            obtain ⟨hlt, hpre, hdig⟩ := hstep u hu1
            have hu2 : u < q a (g + 1 + 1) := lt_of_lt_of_le hu1 hmono1
            have hpre1 : prefixVal a (g + 1) u = u := cost_prefixVal_of_lt hb hu1
            rw [cost_markov_step hb hlt, hpre, cost_markov_step hb hu2, hpre1]
            gcongr
            · exact cost_kappa_ge hb _ _ _ (cost_cflag_le (a := a) _ _)
            · exact cost_kappa_ge hb _ _ _ (cost_cflag_le (a := a) _ _)
    refine le_trans key (measure_mono ?_)
    intro x hx
    simp only [Set.mem_iUnion, mem_range] at hx
    obtain ⟨u, hu, hx0, hxd⟩ := hx
    refine ⟨hx0, ?_⟩
    rw [hxd (g + 2) (by omega), (hstep u hu).2.2]; omega

end GelfondSarnak.PisotNumeration.COst
