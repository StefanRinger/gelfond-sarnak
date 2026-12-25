import GelfondSarnak.Pisot.Greedy

/-!
# Greedy digits at fixed places, upper and lower words (Appendix E before `d:low-boundary`)

`digitAt β x i` is the genuine greedy `β`-digit of `x ≥ 0` at the place `i` (zero above the
leading place). For `x < β^{K+1}` the list `greedyDigitsAt β x K` is the list of these digits at
the places `K, …, 0` (`greedyDigitsAt_eq`), so it splits at a cut `L` into the upper word (places
`K, …, L`) and the lower word (places `L − 1, …, 0`) (`greedyDigitsAt_split`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

/-- The least `K` with `x < β^K`. -/
def topPlace (β x : ℝ) : ℕ := sInf {K : ℕ | x < β ^ K}

/-- The genuine greedy `β`-digit of `x` at the place `i`. -/
def digitAt (β x : ℝ) (i : ℕ) : ℕ :=
  ⌊β * (betaMap β)^[max i (topPlace β x) - i] (x / β ^ (max i (topPlace β x) + 1))⌋₊

/-- The digits at the places `K, K − 1, …, L`, high first. -/
def digitsFromTo (β x : ℝ) (K L : ℕ) : List ℕ :=
  (List.range (K + 1 - L)).map fun j => digitAt β x (K - j)

/-- The lower word at the cut `L`: the digits at the places `L − 1, …, 0`, high first. -/
def lowerDigits (β x : ℝ) (L : ℕ) : List ℕ :=
  (List.range L).map fun j => digitAt β x (L - 1 - j)

section Lemmas

variable {β : ℝ}

theorem lt_pow_topPlace (hβ : 1 < β) (x : ℝ) : x < β ^ topPlace β x := by
  have hne : {K : ℕ | x < β ^ K}.Nonempty := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt x hβ
    exact ⟨K, hK⟩
  exact Nat.sInf_mem hne

theorem pow_le_of_lt_topPlace {x : ℝ} {K : ℕ} (hK : K < topPlace β x) : β ^ K ≤ x := by
  by_contra h
  exact absurd (Nat.sInf_le (show K ∈ {K : ℕ | x < β ^ K} from lt_of_not_ge h)) (not_le.mpr hK)

theorem betaMap_div_pow {x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) {K : ℕ} (hK : x < β ^ (K + 1)) :
    betaMap β (x / β ^ (K + 2)) = x / β ^ (K + 1) := by
  have hb : 0 < β := by linarith
  have h1 : β * (x / β ^ (K + 2)) = x / β ^ (K + 1) := by
    rw [pow_succ β (K + 1)]; field_simp
  have h0 : 0 ≤ x / β ^ (K + 1) := div_nonneg hx (pow_pos hb _).le
  have hlt : x / β ^ (K + 1) < 1 := (div_lt_one (pow_pos hb _)).mpr hK
  rw [betaMap, h1, Int.floor_eq_zero_iff.mpr ⟨h0, hlt⟩]
  simp

/-- One more high place does not change the digit at the place `i`. -/
theorem digit_succ_eq {x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) {K i : ℕ} (hi : i ≤ K)
    (hK : x < β ^ (K + 1)) :
    ⌊β * (betaMap β)^[K + 1 - i] (x / β ^ (K + 1 + 1))⌋₊ =
      ⌊β * (betaMap β)^[K - i] (x / β ^ (K + 1))⌋₊ := by
  have : K + 1 - i = (K - i) + 1 := by omega
  rw [this, Function.iterate_succ_apply, betaMap_div_pow hβ hx hK]

theorem digit_eq_of_le {x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) {K₀ i : ℕ} (hi : i ≤ K₀)
    (hK₀ : x < β ^ (K₀ + 1)) :
    ∀ K, K₀ ≤ K → ⌊β * (betaMap β)^[K - i] (x / β ^ (K + 1))⌋₊ =
      ⌊β * (betaMap β)^[K₀ - i] (x / β ^ (K₀ + 1))⌋₊ := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    have hKx : x < β ^ (K + 1) :=
      lt_of_lt_of_le hK₀ (pow_le_pow_right₀ hβ.le (by omega))
    rw [digit_succ_eq hβ hx (le_trans hi hK) hKx, ih]

/-- The digit at the place `i` computed from any admissible height `K`. -/
theorem digitAt_eq {x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) {K i : ℕ} (hi : i ≤ K)
    (hK : x < β ^ (K + 1)) :
    ⌊β * (betaMap β)^[K - i] (x / β ^ (K + 1))⌋₊ = digitAt β x i := by
  set K' := max i (topPlace β x) with hK'
  have hK'x : x < β ^ (K' + 1) :=
    lt_of_lt_of_le (lt_pow_topPlace hβ x) (pow_le_pow_right₀ hβ.le (by omega))
  rcases le_total K K' with h | h
  · exact (digit_eq_of_le hβ hx hi hK K' h).symm
  · exact digit_eq_of_le hβ hx (le_max_left _ _) hK'x K h

theorem greedyDigitsAt_eq {x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) {K : ℕ} (hK : x < β ^ (K + 1)) :
    greedyDigitsAt β x K = digitsFromTo β x K 0 := by
  unfold greedyDigitsAt digitsFromTo
  rw [Nat.sub_zero]
  apply List.map_congr_left
  intro j hj
  have hj' : j < K + 1 := List.mem_range.mp hj
  have := digitAt_eq hβ hx (show K - j ≤ K by omega) hK
  rwa [show K - (K - j) = j by omega] at this

theorem digitsFromTo_split (x : ℝ) {K L : ℕ} (hL : L ≤ K + 1) :
    digitsFromTo β x K 0 = digitsFromTo β x K L ++ lowerDigits β x L := by
  unfold digitsFromTo lowerDigits
  have hr : List.range (K + 1) = List.range ((K + 1 - L) + L) := by rw [Nat.sub_add_cancel hL]
  rw [Nat.sub_zero, hr, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hj
    simp only [Function.comp_apply]
    congr 1
    omega

theorem greedyDigitsAt_split {x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) {K L : ℕ} (hL : L ≤ K + 1)
    (hK : x < β ^ (K + 1)) :
    greedyDigitsAt β x K = digitsFromTo β x K L ++ lowerDigits β x L := by
  rw [greedyDigitsAt_eq hβ hx hK, digitsFromTo_split x hL]

/-- Above the leading place all digits vanish. -/
theorem digitAt_eq_zero {x : ℝ} (hβ : 1 < β) {i : ℕ} (hi : topPlace β x ≤ i) :
    digitAt β x i = 0 := by
  have hb : 0 < β := by linarith
  unfold digitAt
  rw [max_eq_left hi, Nat.sub_self, Function.iterate_zero_apply]
  apply Nat.floor_eq_zero.mpr
  have hlt : x < β ^ i := lt_of_lt_of_le (lt_pow_topPlace hβ x) (pow_le_pow_right₀ hβ.le hi)
  rw [pow_succ, ← div_div, mul_div_cancel₀ _ hb.ne']
  exact (div_lt_one (pow_pos hb _)).mpr hlt

/-- The leading digit is positive. -/
theorem digitAt_pos {x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) {i : ℕ} (hi : i + 1 = topPlace β x) :
    0 < digitAt β x i := by
  have hb : 0 < β := by linarith
  have hlow : β ^ i ≤ x := pow_le_of_lt_topPlace (by omega)
  have hup : x < β ^ (i + 1) := hi ▸ lt_pow_topPlace hβ x
  rw [← digitAt_eq hβ hx (le_refl i) hup, Nat.sub_self, Function.iterate_zero_apply]
  apply Nat.floor_pos.mpr
  rw [pow_succ, ← div_div, mul_div_cancel₀ _ hb.ne']
  exact (one_le_div (pow_pos hb _)).mpr hlow

/-- If two inputs agree at every place `≥ L`, the second is below `β^{K+1}` for every height
`K ≥ max L (topPlace x)`. -/
theorem lt_pow_of_digits_agree {x y : ℝ} (hβ : 1 < β) (hy : 0 ≤ y) {L K : ℕ}
    (hKL : L ≤ K) (hKx : topPlace β x ≤ K)
    (hagree : ∀ i, L ≤ i → digitAt β y i = digitAt β x i) :
    y < β ^ (K + 1) := by
  by_contra h
  push Not at h
  set t := topPlace β y with ht
  have hKt : K + 1 < t := by
    by_contra h'
    push Not at h'
    exact absurd (lt_of_lt_of_le (lt_pow_topPlace hβ y) (pow_le_pow_right₀ hβ.le h')) (not_lt.mpr h)
  have hpos := digitAt_pos hβ hy (show (t - 1) + 1 = topPlace β y by omega)
  rw [hagree (t - 1) (by omega), digitAt_eq_zero hβ (by omega)] at hpos
  exact lt_irrefl 0 hpos

end Lemmas

end

end GelfondSarnak.Pisot
