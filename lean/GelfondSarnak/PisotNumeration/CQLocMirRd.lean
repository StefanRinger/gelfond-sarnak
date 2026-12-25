import GelfondSarnak.PisotNumeration.CQLocMir

/-!
# Paired quadratic words: the mirror words are grid readings

Paper, proof of Proposition `c:quadratic-sampling`: "the mirror word is read from the same
upper point". For an integer `v ≥ 0`, `m ≥ 2W` and the upper point `p_b(v)`, `b = m + W + 1`,
the word of `v β^m` on `[0, W)` (for `m = rW − 1` the mirror word of the window
`[rW − W, rW)`, `cqlocMirWord`) is a function of the grid cell of `p_b(v)` (any grid of
denominator `R ≥ Q^{10}`), outside a set of cells of Haar measure `O(Q^{−c})`
(`CQuadData.cqloc_mir_read`).

The low half (`W₁ = ⌊W/2⌋` digits) is read at `T_{e₁,n₁} p_b(v) = p_{2W₁}(vβ^m)`, the high half
(`W₂ = W − W₁` digits) at `T_{e₂,n₂} p_b(v) = p_{W+W₂}(vβ^m)`, by `c:window-reading` (a) at the
widths `W₁, W₂` with the radius `L β^7 (β^{W_k})^{−10}`, which dominates the image of a grid cell
(`n₁ = W + 1 + 2W₁`, `n₂ = 2W + 1 + W₂`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-- `clocWord x h (a + b) = clocWord x h a ++ clocWord x (h − a) b`. -/
theorem cqloc_clocWord_append {β : ℝ} [Fact (IsIntegral ℤ β)] (x : ℝ) (h a b : ℕ) :
    clocWord β x h (a + b) = clocWord β x h a ++ clocWord β x (h - a) b := by
  unfold clocWord
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]
  congr 1
  omega

namespace CQuadData

variable (q : CQuadData)

/-- The comparison of the radii: `L β^n / R ≤ L β^7 (β^{W'})^{−10}` if `R ≥ (β^W)^{10}` and
`n + 10 W' ≤ 7 + 10 W`. -/
theorem cqloc_radius (h : q.σ = -1) {W W' n R : ℕ} (hR : ((q.β : ℝ) ^ W) ^ (10 : ℕ) ≤ R)
    (hn : n + 10 * W' ≤ 7 + 10 * W) :
    q.cqlocLip * q.β ^ n / R ≤ q.cqlocLip * q.β ^ 7 * ((q.β : ℝ) ^ W') ^ (-10 : ℝ) := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  have hL := q.cqloc_Lip_pos h
  have hW0 : (0 : ℝ) < ((q.β : ℝ) ^ W) ^ (10 : ℕ) := by positivity
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le hW0 hR
  have e1 : ((q.β : ℝ) ^ W') ^ (-10 : ℝ) = (q.β ^ (10 * W'))⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← pow_mul, mul_comm]
  rw [e1, div_le_iff₀ hR0]
  have h1 : q.β ^ n * q.β ^ (10 * W') ≤ q.β ^ 7 * q.β ^ (10 * W) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hb.le (by omega)
  have h2 : q.β ^ 7 * q.β ^ (10 * W) ≤ q.β ^ 7 * R := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm, pow_mul]; exact hR
  have hpos : 0 < q.β ^ (10 * W') := by positivity
  have key : q.β ^ n ≤ q.β ^ 7 * R * (q.β ^ (10 * W'))⁻¹ := by
    calc q.β ^ n = q.β ^ n * q.β ^ (10 * W') * (q.β ^ (10 * W'))⁻¹ := by
          field_simp
      _ ≤ q.β ^ 7 * R * (q.β ^ (10 * W'))⁻¹ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (inv_nonneg.2 hpos.le)
  calc q.cqlocLip * q.β ^ n ≤ q.cqlocLip * (q.β ^ 7 * R * (q.β ^ (10 * W'))⁻¹) :=
        mul_le_mul_of_nonneg_left key hL.le
    _ = _ := by ring

/-- `(β^{W'})^{−c} ≤ (β^W)^{−c/3}` for `W ≤ 3W'`, `c ≥ 0`. -/
theorem cqloc_rpow_third {c : ℝ} (hc : 0 ≤ c) {W W' : ℕ} (hW : W ≤ 3 * W') :
    ((q.β : ℝ) ^ W') ^ (-c) ≤ ((q.β : ℝ) ^ W) ^ (-(c / 3)) := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  rw [← Real.rpow_natCast q.β W', ← Real.rpow_natCast q.β W, ← Real.rpow_mul hb0.le,
    ← Real.rpow_mul hb0.le]
  refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
  have : (W : ℝ) ≤ 3 * W' := by exact_mod_cast hW
  nlinarith

/-- Paper: c:quadratic-sampling (with c:quadratic-reflection and c:window-reading (a)). For
large `W`, every grid of denominator `R ≥ Q^{10}` and every `m ≥ 2W`, the word of `v β^m` on
`[0, W)` is a function `read` of the cell of `p_{m+W+1}(v)`, `v ∈ ℕ`, outside cells of Haar
measure `≤ C Q^{−c}`. -/
theorem cqloc_mir_read (h : q.σ = -1) (hwin : CTorWindowStatement q.β)
    (hcode : CTorCodeStatement q.β) :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ R : ℕ, 0 < R →
      ((q.β : ℝ) ^ W) ^ (10 : ℕ) ≤ R → ∀ m : ℕ, 2 * W ≤ m →
      ∃ (read : (Fin (dimP q.β) → Fin R) → List ℕ) (bad : Set (Fin (dimP q.β) → Fin R)),
        volume (⋃ g ∈ bad, ctorCell R g) ≤ ENNReal.ofReal (C * ((q.β : ℝ) ^ W) ^ (-c)) ∧
        ∀ g ∉ bad, ∀ v : ℕ,
          ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ (m + W + 1)))) ∈ ctorCell R g →
          read g = clocWord q.β ((v : ℝ) * q.β ^ m) W W := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  have hL := q.cqloc_Lip_pos h
  obtain ⟨c₁, C₁, hc₁, W₀', hW₀'⟩ := hwin.1 (q.cqlocLip * q.β ^ 7) (by positivity)
  refine ⟨c₁ / 3, 2 * |C₁|, by positivity, 2 * W₀' + 2, fun W hW R hR hRW m hm => ?_⟩
  set W₁ := W / 2 with hW₁
  set W₂ := W - W / 2 with hW₂
  have hW₁0 : W₀' ≤ W₁ := by omega
  have hW₂0 : W₀' ≤ W₂ := by omega
  obtain ⟨E₁, hE₁v, hE₁⟩ := hW₀' W₁ hW₁0
  obtain ⟨E₂, hE₂v, hE₂⟩ := hW₀' W₂ hW₂0
  -- the two mirror maps
  set e₁ := m - 2 * W₁ with he₁
  set n₁ := W + 1 + 2 * W₁ with hn₁
  set e₂ := m - (W + W₂) with he₂
  set n₂ := 2 * W + 1 + W₂ with hn₂
  have hlip : ∀ (e n W' : ℕ), n + 10 * W' ≤ 7 + 10 * W → ∀ g (x₁ x₂ : CTorV q.β),
      x₁ ∈ ctorCell R g → x₂ ∈ ctorCell R g → ∀ i,
      dist (ctorEndo (q.cqlocT e n) x₁ i) (ctorEndo (q.cqlocT e n) x₂ i) ≤
        q.cqlocLip * q.β ^ 7 * ((q.β : ℝ) ^ W') ^ (-10 : ℝ) :=
    fun e n W' hn g x₁ x₂ h₁ h₂ i =>
      (q.cqloc_cell_close h hR e n h₁ h₂ i).trans (q.cqloc_radius h hRW hn)
  obtain ⟨read₁, bad₁, hbad₁, hread₁⟩ := cqloc_read_robust (n := W₁) (q.cqlocT e₁ n₁) E₁ hE₁
    (hlip e₁ n₁ W₁ (by omega))
  obtain ⟨read₂, bad₂, hbad₂, hread₂⟩ := cqloc_read_robust (n := W₂) (q.cqlocT e₂ n₂) E₂ hE₂
    (hlip e₂ n₂ W₂ (by omega))
  refine ⟨fun g => read₂ g ++ read₁ g, bad₁ ∪ bad₂, ?_, ?_⟩
  · -- the measure of the bad cells
    have hsub : (⋃ g ∈ bad₁ ∪ bad₂, ctorCell R g) ⊆
        ctorEndo (q.cqlocT e₁ n₁) ⁻¹' E₁ ∪ ctorEndo (q.cqlocT e₂ n₂) ⁻¹' E₂ := by
      intro x hx
      obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hx
      rcases hg with hg | hg
      · exact Or.inl (hbad₁ (Set.mem_iUnion₂.2 ⟨g, hg, hxg⟩))
      · exact Or.inr (hbad₂ (Set.mem_iUnion₂.2 ⟨g, hg, hxg⟩))
    have h1 := ctorTor_mp_preimage_le (q.cqloc_T_mp e₁ n₁) E₁
    have h2 := ctorTor_mp_preimage_le (q.cqloc_T_mp e₂ n₂) E₂
    have hr1 := q.cqloc_rpow_third hc₁.le (W := W) (W' := W₁) (by omega)
    have hr2 := q.cqloc_rpow_third hc₁.le (W := W) (W' := W₂) (by omega)
    have hp1 : (0 : ℝ) ≤ ((q.β : ℝ) ^ W₁) ^ (-c₁) := by positivity
    have hp2 : (0 : ℝ) ≤ ((q.β : ℝ) ^ W₂) ^ (-c₁) := by positivity
    calc volume (⋃ g ∈ bad₁ ∪ bad₂, ctorCell R g)
        ≤ volume (ctorEndo (q.cqlocT e₁ n₁) ⁻¹' E₁ ∪ ctorEndo (q.cqlocT e₂ n₂) ⁻¹' E₂) :=
          measure_mono hsub
      _ ≤ volume (ctorEndo (q.cqlocT e₁ n₁) ⁻¹' E₁) + volume (ctorEndo (q.cqlocT e₂ n₂) ⁻¹' E₂) :=
          measure_union_le _ _
      _ ≤ volume E₁ + volume E₂ := add_le_add h1 h2
      _ ≤ ENNReal.ofReal (C₁ * ((q.β : ℝ) ^ W₁) ^ (-c₁)) +
            ENNReal.ofReal (C₁ * ((q.β : ℝ) ^ W₂) ^ (-c₁)) := add_le_add hE₁v hE₂v
      _ ≤ ENNReal.ofReal (|C₁| * ((q.β : ℝ) ^ W) ^ (-(c₁ / 3))) +
            ENNReal.ofReal (|C₁| * ((q.β : ℝ) ^ W) ^ (-(c₁ / 3))) := by
          exact add_le_add (ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_right (le_abs_self C₁) hp1).trans
              (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _))))
            (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_abs_self C₁) hp2).trans
              (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))))
      _ = ENNReal.ofReal (2 * |C₁| * ((q.β : ℝ) ^ W) ^ (-(c₁ / 3))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · -- the reading
    intro g hg v hx
    have hg₁ : g ∉ bad₁ := fun h' => hg (Or.inl h')
    have hg₂ : g ∉ bad₂ := fun h' => hg (Or.inr h')
    set x : ℝ := (v : ℝ) * q.β ^ m with hxdef
    have hx0 : 0 ≤ x := by positivity
    have hpt : ∀ e n : ℕ, e + n = m + W + 1 → ∀ k : ℕ, e + k = m →
        ctorEndo (q.cqlocT e n) (ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ (m + W + 1))))) =
          ctorProj (physPoint q.β (-(x / q.β ^ k))) := by
      intro e n hen k hek
      rw [← hen, q.cqloc_T_point h v e n, hxdef, ← hek, pow_add, mul_div_assoc,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hb0.ne')]
    -- the low half
    have hlow : read₁ g = clocWord q.β x W₁ W₁ := by
      obtain ⟨κ, hκ, -⟩ := hcode.1 x hx0 (2 * W₁) (2 * W₁) le_rfl
      have hr := hread₁ g hg₁ _ hx
      rw [hpt e₁ n₁ (by omega) (2 * W₁) (by omega)] at hr
      rw [← hr κ, hκ]
      have := csmp4_clocWord_drop (β := q.β) x (2 * W₁) W₁
      unfold clocWord at this
      rw [this, show 2 * W₁ - W₁ = W₁ by omega]
      rfl
    -- the high half
    have hhigh : read₂ g = clocWord q.β x W W₂ := by
      obtain ⟨κ, hκ, -⟩ := hcode.1 x hx0 (W + W₂) (2 * W₂) (by omega)
      have hr := hread₂ g hg₂ _ hx
      rw [hpt e₂ n₂ (by omega) (W + W₂) (by omega)] at hr
      rw [← hr κ, hκ]
      have := csmp4_clocWord_drop (β := q.β) x (W + W₂) W₂
      unfold clocWord at this
      rw [this, show W + W₂ - W₂ = W by omega]
      rfl
    show read₂ g ++ read₁ g = clocWord q.β x W W
    rw [hlow, hhigh, show W = W₂ + W₁ by omega, cqloc_clocWord_append,
      show W₂ + W₁ - W₂ = W₁ by omega]

end CQuadData

end GelfondSarnak.PisotNumeration
