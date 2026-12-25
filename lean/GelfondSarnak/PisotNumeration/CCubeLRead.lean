import GelfondSarnak.PisotNumeration.CCubeKRegProb

/-!
# Readings on remainder intervals (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "In a marker chart, choose a whole
greedy cylinder inside an open horizontal interval, append `g₀` zeros …"; "For `0 < t < M`, the
point `x_* + p(t)` has the same upper context and then the greedy digits of `t`."

* `ccubeL_trunc`: a coding of depth `n` truncates to every depth `n' ≤ n`.
* `ccubeL_ctx`: if `u` is legal and resets the cap to `1`, every `ρ` in the open interval
  `(val u, val u + 1)/β^{|u|}` has greedy prefix `u`, with no vanishing greedy remainder.
* `ccubeL_marker_reads`: below a marker whose forced remainder lies in such an interval, every
  coding word carries `u` right below the marker.
* `ccubeL_rem_lip`, `ccubeL_rem_target`: the forced remainder is Lipschitz in the chart and every
  value close to `ρ(a)` is attained near `a`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Truncation of a coding of depth `n` to the depth `n' ≤ n`. -/
theorem ccubeL_trunc (hP : IsPisot β) {q : CTorV β} {n n' : ℕ} (hn : n' ≤ n)
    (κ : CTorCoding β q n) :
    ∃ κ' : CTorCoding β q n', κ'.lift = κ.lift ∧ κ'.word = κ.word.take n' := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨hid, h0, hcap⟩ := κ.rem_at hβ0 hn
  have hlegal := κ.legal_word
  rw [← List.take_append_drop n' κ.word, Legal, legalFrom_append] at hlegal
  exact ⟨{
    lift := κ.lift
    proj_lift := κ.proj_lift
    phys_nonpos := κ.phys_nonpos
    neg_phys_le_one := κ.neg_phys_le_one
    conj_le := κ.conj_le
    word := κ.word.take n'
    length_word := List.length_take_of_le (by rw [κ.length_word]; exact hn)
    legal_word := hlegal.1
    rem_nonneg := by rw [← hid]; exact h0
    rem_le_cap := by rw [← hid]; exact hcap }, rfl, rfl⟩

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:cube (context reading). If `u` is legal and resets the cap to `1`, then every
`ρ ∈ (val u, val u + 1)/β^{|u|}` has the greedy prefix `u`, and no greedy remainder
`T^j ρ`, `1 ≤ j ≤ |u|`, vanishes. -/
theorem ccubeL_ctx (hP : IsPisot β) {u : List ℕ} (hu : Legal β u) (hcap : capAfter β 1 u = 1)
    {ρ : ℝ} (h0 : hornerR β u / β ^ u.length < ρ)
    (h1 : ρ < (hornerR β u + 1) / β ^ u.length) :
    ccubeGreedy β u.length ρ = u ∧ (∀ j, 1 ≤ j → j ≤ u.length → (betaMap β)^[j] ρ ≠ 0) ∧
      (betaMap β)^[u.length] ρ = β ^ u.length * ρ - hornerR β u := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hpow : 0 < β ^ u.length := pow_pos hβ0 _
  have hv0 := hornerR_nonneg hβ0.le u
  have e0 : hornerR β u < β ^ u.length * ρ := by
    rw [div_lt_iff₀ hpow] at h0; linarith
  have e1 : β ^ u.length * ρ < hornerR β u + 1 := by
    rw [lt_div_iff₀ hpow] at h1; linarith
  have hρ0 : 0 ≤ ρ := by
    have : 0 ≤ hornerR β u / β ^ u.length := div_nonneg hv0 hpow.le
    linarith
  obtain ⟨hdig, hT⟩ := greedy_of_legal hβ u 1 ρ hρ0 le_rfl hu (by linarith)
    (by rw [hcap]; linarith)
  refine ⟨?_, ?_, hT⟩
  · unfold ccubeGreedy
    refine List.ext_get (by simp) fun k hk1 hk2 => ?_
    have := hdig k hk2
    simpa using this
  · intro j hj1 hj2 hz
    have hpos : 0 < (betaMap β)^[u.length] ρ := by rw [hT]; linarith
    rw [show u.length = (u.length - j) + j by omega, Function.iterate_add_apply, hz,
      ctorTor_betaMap_iterate_zero] at hpos
    exact lt_irrefl _ hpos

/-- Paper: c:cube (reading on a remainder interval). Below a marker whose forced remainder lies
in `(val u, val u + 1)/β^{|u|}` every coding word carries `u` right below the marker. -/
theorem ccubeL_marker_reads (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {q : CTorV β} {m n : ℕ}
    {yy : Fin (dimP β) → ℝ} (hy : yy ∈ ctorBox a ε) (hqy : (ctorA β)^[m] q = ctorProj yy)
    {u : List ℕ} (hu : Legal β u) (hcap : capAfter β 1 u = 1)
    (h0 : hornerR β u / β ^ u.length < ccubeKRem β J₀ c₀ yy)
    (h1 : ccubeKRem β J₀ c₀ yy < (hornerR β u + 1) / β ^ u.length)
    (hn : m + J₀ + u.length ≤ n) :
    ∀ w ∈ ccubeWords n q, CCubeHas (m + J₀) u w := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  rintro w ⟨κ, rfl⟩
  obtain ⟨hgr, hgen, -⟩ := ccubeL_ctx hP hu hcap h0 h1
  obtain ⟨κ₀, -, hκ₀w⟩ := ccubeL_trunc hP hn κ
  obtain ⟨κ₁, hκ₁l, hκ₁w⟩ := CTorCoding.restrict' hP (j := m) (k := J₀ + u.length)
    (by omega) κ₀
  obtain ⟨κ₁', hκ₁'l, hκ₁'w⟩ := CTorCoding.castPt hqy κ₁
  have hlift := (hmark yy hy).2 (J₀ + u.length) (by omega) κ₁'
  obtain ⟨κ₂, hκ₂l, hκ₂w⟩ := CTorCoding.restrict' hP (j := J₀) (k := u.length) rfl κ₁'
  rw [hlift] at hκ₂l
  have hr : -phys β κ₂.lift = ccubeKRem β J₀ c₀ yy := by rw [hκ₂l]; rfl
  have hword := κ₂.word_eq_dg hβ0 (by rw [hr]; exact (ccubeK_rem_lt_one hmark hy).2)
    (by rw [hr]; exact hgen)
  have hd : κ₂.word = (κ.word.take (m + J₀ + u.length)).drop (m + J₀) := by
    rw [hκ₂w, hκ₁'w, hκ₁w, hκ₀w, List.drop_drop]
  rw [hr] at hword
  have hgr' : (List.range u.length).map (dg β (ccubeKRem β J₀ c₀ yy)) = u := hgr
  rw [hgr', hd] at hword
  unfold CCubeHas
  rw [List.drop_take, Nat.add_sub_cancel_left] at hword
  exact hword

/-- The forced remainder is Lipschitz: `|ρ(y) − ρ(y')| ≤ β^{J₀} (∑_k β^k) max_k |y_k − y'_k|`. -/
theorem ccubeL_rem_lip (hP : IsPisot β) (J₀ : ℕ) (c₀ : Fin (dimP β) → ℤ)
    (y y' : Fin (dimP β) → ℝ) {r : ℝ} (hr : ∀ k, |y k - y' k| ≤ r) :
    |ccubeKRem β J₀ c₀ y - ccubeKRem β J₀ c₀ y'| ≤
      β ^ J₀ * (∑ k : Fin (dimP β), β ^ (k : ℕ)) * r := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have e : ccubeKRem β J₀ c₀ y - ccubeKRem β J₀ c₀ y' = -(β ^ J₀ * phys β (y - y')) := by
    unfold ccubeKRem
    rw [phys_add, phys_add, ctorTor_phys_Amul_iter, ctorTor_phys_Amul_iter, phys_sub]
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos (pow_pos hβ0 _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hβ0 _).le
  unfold phys
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul, abs_of_pos (pow_pos hβ0 _), mul_comm]
  exact mul_le_mul_of_nonneg_left (hr k) (pow_pos hβ0 _).le

/-- A bound for the coordinates of `physPoint`. -/
theorem ccubeL_physPoint_abs (t : ℝ) (k : Fin (dimP β)) :
    |physPoint β t k| ≤ |t| * ∑ i : Fin (dimP β), |eta β i| := by
  unfold physPoint
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => |eta β i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ k)) (abs_nonneg _)

/-- Every remainder value is attained by a translate of the chart point along the physical
direction: `ρ(y + physPoint(−S)) = ρ(y) + β^{J₀} S`. -/
theorem ccubeL_rem_target (J₀ : ℕ) (c₀ : Fin (dimP β) → ℤ) (y : Fin (dimP β) → ℝ) (t : ℝ) :
    ccubeKRem β J₀ c₀ (y + physPoint β (-((t - ccubeKRem β J₀ c₀ y) / β ^ J₀))) = t ∨
      β ^ J₀ = 0 := by
  by_cases h : β ^ J₀ = 0
  · exact Or.inr h
  · left
    rw [ccubeK_rem_add_physPoint]
    field_simp
    ring

end GelfondSarnak.PisotNumeration
