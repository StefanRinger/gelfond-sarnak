import GelfondSarnak.Pisot.Field

/-!
# Genuine greedy `β`-digits (Appendix C)

The genuine greedy `β`-digits of `x ≥ 0` at the places `K, …, 0` (for `x < β^{K+1}`) are the
first `K + 1` digits `⌊β T^j(y)⌋` of `y = x / β^{K+1} ∈ [0, 1)` under the `β`-transformation
`T(t) = βt mod 1` (`greedyDigitsAt`, high first). They lie in `{0, …, ⌊β⌋}`
(`greedyDigitsAt_le`), and their value `Y = ∑ d_i β^i` (`hornerR`) satisfies
`0 ≤ x − Y < 1` (`sub_hornerR_greedy`): the omitted fraction is `T^{K+1}(y) ∈ [0,1)`.

Proof of Theorem `c:trace-address`, first display: for a Pisot number the conjugate sums of
`Y` are geometric, so `|x − Tr(Y)| < C_β = 1 + ⌊β⌋ ∑_{γ ≠ β} (1 − |γ|)⁻¹`
(`abs_sub_trace_hornerK_lt`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

/-- The `β`-transformation `t ↦ βt − ⌊βt⌋`. -/
def betaMap (β t : ℝ) : ℝ := β * t - ⌊β * t⌋

/-- The greedy `β`-digits of `x` at the places `K, …, 0`, high first: the first `K + 1` digits
`⌊β T^j(x / β^{K+1})⌋` of `x / β^{K+1}` under the `β`-transformation. For `0 ≤ x < β^{K+1}`
these are the nonnegative digits of the greedy expansion of `x`, padded by high zeros. -/
def greedyDigitsAt (β x : ℝ) (K : ℕ) : List ℕ :=
  (List.range (K + 1)).map fun j => ⌊β * (betaMap β)^[j] (x / β ^ (K + 1))⌋₊

/-- A digit as a letter of the alphabet `{0, …, q}` (genuine greedy digits are `≤ ⌊β⌋`). -/
def digitLetter (q d : ℕ) : Fin (q + 1) := ⟨min d q, Nat.lt_succ_of_le (min_le_right d q)⟩

theorem digitLetter_val {q d : ℕ} (h : d ≤ q) : (digitLetter q d : ℕ) = d := by
  simp [digitLetter, h]

/-- Value of a digit string read high first (Horner), in `ℝ`. -/
def hornerR (β : ℝ) (l : List ℕ) : ℝ := l.foldl (fun (a : ℝ) (d : ℕ) => β * a + (d : ℝ)) 0

/-- Value of a digit string read high first (Horner), in `ℚ(β)`. -/
def hornerK (β : ℝ) (l : List ℕ) : Fld β :=
  l.foldl (fun (a : Fld β) (d : ℕ) => gen β * a + (d : Fld β)) 0

theorem hornerR_append (β : ℝ) (l : List ℕ) (d : ℕ) :
    hornerR β (l ++ [d]) = β * hornerR β l + d := by
  simp [hornerR, List.foldl_append]

theorem hornerK_append (β : ℝ) (l : List ℕ) (d : ℕ) :
    hornerK β (l ++ [d]) = gen β * hornerK β l + d := by
  simp [hornerK, List.foldl_append]

@[simp] theorem hornerR_nil (β : ℝ) : hornerR β [] = 0 := rfl
@[simp] theorem hornerK_nil (β : ℝ) : hornerK β [] = 0 := rfl

theorem coe_hornerK (β : ℝ) (l : List ℕ) : ((hornerK β l : Fld β) : ℝ) = hornerR β l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l d ih =>
    rw [hornerK_append, hornerR_append]
    push_cast
    rw [ih, coe_gen]

theorem emb_hornerK (β : ℝ) (ψ : Emb β) (l : List ℕ) :
    ψ (hornerK β l) = l.foldl (fun (a : ℂ) (d : ℕ) => ψ (gen β) * a + (d : ℂ)) 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [hornerK]
  | append_singleton l d ih =>
    rw [hornerK_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, map_add,
      map_mul, map_natCast]

theorem betaMap_nonneg (β t : ℝ) : 0 ≤ betaMap β t := Int.fract_nonneg (β * t)

theorem betaMap_lt_one (β t : ℝ) : betaMap β t < 1 := Int.fract_lt_one (β * t)

theorem iterate_betaMap_mem {β y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (j : ℕ) :
    0 ≤ (betaMap β)^[j] y ∧ (betaMap β)^[j] y < 1 := by
  cases j with
  | zero => exact ⟨hy0, hy1⟩
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact ⟨betaMap_nonneg _ _, betaMap_lt_one _ _⟩

/-- One step of the greedy expansion: `βt = ⌊βt⌋ + T(t)` for `t ≥ 0`. -/
theorem mul_eq_floor_add_betaMap {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    β * t = (⌊β * t⌋₊ : ℝ) + betaMap β t := by
  have h0 : 0 ≤ β * t := mul_nonneg hβ ht
  rw [betaMap, ← Int.natCast_floor_eq_floor h0]
  push_cast
  ring

/-- `β^n y = ∑_{j<n} ⌊β T^j y⌋ β^{n−1−j} + T^n y` for `y ∈ [0,1)`, as a Horner value. -/
theorem pow_mul_eq_horner_add {β y : ℝ} (hβ : 0 ≤ β) (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    β ^ n * y = hornerR β ((List.range n).map fun j => ⌊β * (betaMap β)^[j] y⌋₊) +
      (betaMap β)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, hornerR_append, pow_succ',
      mul_assoc, ih, Function.iterate_succ_apply']
    have := mul_eq_floor_add_betaMap hβ (iterate_betaMap_mem (β := β) hy0 hy1 n).1
    rw [mul_add]
    linarith [this]

/-- The genuine greedy digits have value within `[0, 1)` below `x`. -/
theorem sub_hornerR_greedy {β x : ℝ} (hβ : 1 < β) (hx0 : 0 ≤ x) (K : ℕ)
    (hx : x < β ^ (K + 1)) :
    0 ≤ x - hornerR β (greedyDigitsAt β x K) ∧ x - hornerR β (greedyDigitsAt β x K) < 1 := by
  have hpos : 0 < β ^ (K + 1) := pow_pos (by linarith) _
  have hy0 : 0 ≤ x / β ^ (K + 1) := div_nonneg hx0 hpos.le
  have hy1 : x / β ^ (K + 1) < 1 := (div_lt_one hpos).mpr hx
  have h := pow_mul_eq_horner_add (β := β) (by linarith) hy0 hy1 (K + 1)
  have hxy : β ^ (K + 1) * (x / β ^ (K + 1)) = x := by field_simp
  rw [hxy] at h
  have hT := iterate_betaMap_mem (β := β) hy0 hy1 (K + 1)
  have hg : greedyDigitsAt β x K =
      (List.range (K + 1)).map fun j => ⌊β * (betaMap β)^[j] (x / β ^ (K + 1))⌋₊ := rfl
  rw [hg]
  constructor <;> linarith [hT.1, hT.2]

/-- Genuine greedy digits are at most `⌊β⌋`. -/
theorem greedyDigitsAt_le {β x : ℝ} (hβ : 1 < β) (hx0 : 0 ≤ x) (K : ℕ)
    (hx : x < β ^ (K + 1)) : ∀ d ∈ greedyDigitsAt β x K, d ≤ ⌊β⌋₊ := by
  have hpos : 0 < β ^ (K + 1) := pow_pos (by linarith) _
  have hy0 : 0 ≤ x / β ^ (K + 1) := div_nonneg hx0 hpos.le
  have hy1 : x / β ^ (K + 1) < 1 := (div_lt_one hpos).mpr hx
  intro d hd
  simp only [greedyDigitsAt, List.mem_map, List.mem_range] at hd
  obtain ⟨j, -, rfl⟩ := hd
  have hT := iterate_betaMap_mem (β := β) hy0 hy1 j
  apply Nat.floor_le_floor
  nlinarith [hT.1, hT.2]

open Classical in
/-- The constant `C_β = 1 + ⌊β⌋ ∑_{γ ≠ β} (1 − |γ|)⁻¹` of the proof of `c:trace-address`. -/
def traceConst (β : ℝ) [Fact (IsIntegral ℤ β)] : ℝ :=
  1 + ⌊β⌋₊ * ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), (1 - ‖ψ (gen β)‖)⁻¹

/-- The conjugates of a digit string with digits `≤ q` are bounded geometrically. -/
theorem norm_foldl_le {γ : ℂ} (hγ : ‖γ‖ < 1) {q : ℕ} (l : List ℕ) (hl : ∀ d ∈ l, d ≤ q) :
    ‖l.foldl (fun (a : ℂ) (d : ℕ) => γ * a + (d : ℂ)) 0‖ ≤ q * (1 - ‖γ‖)⁻¹ := by
  have h1 : 0 < 1 - ‖γ‖ := by linarith
  have key : ∀ (l : List ℕ) (a : ℂ), (∀ d ∈ l, d ≤ q) → ‖a‖ ≤ q * (1 - ‖γ‖)⁻¹ →
      ‖l.foldl (fun (a : ℂ) (d : ℕ) => γ * a + (d : ℂ)) a‖ ≤ q * (1 - ‖γ‖)⁻¹ := by
    intro l
    induction l with
    | nil => intro a _ ha; simpa using ha
    | cons d l ih =>
      intro a hl ha
      refine ih _ (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')) ?_
      have hd : (d : ℝ) ≤ q := by exact_mod_cast hl d List.mem_cons_self
      calc ‖γ * a + d‖ ≤ ‖γ‖ * ‖a‖ + d := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_natCast]
        _ ≤ ‖γ‖ * (q * (1 - ‖γ‖)⁻¹) + q := by gcongr
        _ = q * (1 - ‖γ‖)⁻¹ := by field_simp; ring
  exact key l 0 hl (by simp; positivity)

/-- Proof of Theorem `c:trace-address`, first display: `|x − Tr(Y)| < C_β` for the genuine
greedy part `Y = ∑ d_i β^i` of `0 ≤ x < β^{K+1}`. -/
theorem abs_sub_trace_hornerK_lt {β : ℝ} [Fact (IsIntegral ℤ β)] (hP : IsPisot β) {x : ℝ}
    (hx0 : 0 ≤ x) (K : ℕ) (hx : x < β ^ (K + 1)) :
    |x - (Algebra.trace ℚ (Fld β) (hornerK β (greedyDigitsAt β x K)) : ℝ)| < traceConst β := by
  classical
  set l := greedyDigitsAt β x K
  have hl := greedyDigitsAt_le hP.2.1 hx0 K hx
  have hsub := sub_hornerR_greedy hP.2.1 hx0 K hx
  have htr := trace_eq_real_add (hornerK β l)
  rw [coe_hornerK] at htr
  set T : ℚ := Algebra.trace ℚ (Fld β) (hornerK β l)
  set E := ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), ψ (hornerK β l)
  have hE : ‖E‖ ≤ ⌊β⌋₊ * ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
      (1 - ‖ψ (gen β)‖)⁻¹ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ hψ => ?_)
    rw [emb_hornerK]
    exact norm_foldl_le (norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)) l hl
  have hTR : (T : ℝ) = hornerR β l + E.re := by
    have := congrArg Complex.re htr
    simpa using this
  have hEre : |E.re| ≤ ‖E‖ := Complex.abs_re_le_norm E
  unfold traceConst
  rw [hTR]
  have : |x - (hornerR β l + E.re)| ≤ |x - hornerR β l| + |E.re| := by
    rw [show x - (hornerR β l + E.re) = (x - hornerR β l) + (-E.re) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  rw [abs_of_nonneg hsub.1] at this
  linarith [hsub.2]

end

end GelfondSarnak.Pisot
