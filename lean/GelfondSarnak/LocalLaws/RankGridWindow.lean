import GelfondSarnak.LocalLaws.RankInnerStatements
import GelfondSarnak.PisotNumeration.CTorWindow
import GelfondSarnak.PisotNumeration.CTorCoding
import GelfondSarnak.PisotNumeration.CRankDisp
import GelfondSarnak.Pisot.Represent
import Mathlib.MeasureTheory.Function.Floor

/-!
# The grid reading of the inner digits and the rank displacement

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraph "The rank
displacement": "For genuine digits Lemma `c:window-reading` gives the required grid at height
`ℓ_i = i + 2u`, with denominator `⌈H^{10}⌉`. For ranks put `Y(v) = ∑_i d_i(v)β^i`. The word of
`Y(v)` is genuinely greedy, and (c:rank-displacement) gives `|Y(v) − v/c| ≤ C`. Consequently
`dist(p_{ℓ_i}(Y(v)), p_{ℓ_i}(v/c)) ≪ β^{−w−2u} = o(H^{−10})`. The proof of Lemma
`c:window-reading` permits any fixed multiple of `H^{−10}` in the displacement […]. Thus its
reading at `p_{ℓ_i}(v/c)` equals `d_i(v)` outside the exceptional grid cells of Haar mass
`O(H^{−c₀})`. […] At the model input use the unshifted point `p_{ℓ_i}(U)` in both cases."

* `rgrid_window_grid`: the grid form of `c:window-reading` with a displacement `C'Q^{−10}`
  (derived from the perturbation form `PisotNumeration.ctor_window_a` exactly as `PisotNumeration.ctor_window_b`);
* `rgrid_read_digit`: the reading of a good cell near `p_{i+2u}(x)` is the genuine digit
  `e_i(x)` (codings of actual inputs: `PisotNumeration.ctor_code_statement`);
* `rgrid_digitAt_hornerR`: the greedy digits of the value of a legal word are its digits;
* `rgrid_rank_digit`, `rgrid_rank_disp`: `d_i(v) = e_i(Y(v))` and `|Y(v) − v/c| ≤ C_d/c`
  (`PisotNumeration.crank_disp`);
* `rgrid_torPt_dist`: `dist(p_ℓ(x)_p, p_ℓ(y)_p) ≤ |x − y|β^{−ℓ}|η_p|`;
* `rgrid_digitAt_measurableOn`: the digit `e_i(x)` is a measurable function of `x` on `[0, β^h)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:window-reading, grid form with displacement: for every `C' ≥ 0` the window of
every coding of depth `2W` of every point within `C'Q^{−10}` of a good cell is the reading of the
cell; the bad cells have measure `O(Q^{−c})`. -/
theorem rgrid_window_grid (hW : WeakFiniteness) (hP : IsPisot β) (C' : ℝ) (hC' : 0 ≤ C') :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∃ (read : (Fin (dimP β) → Fin ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊) → List ℕ)
        (bad : Set (Fin (dimP β) → Fin ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊)),
        volume (⋃ g ∈ bad, ctorCell ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ g) ≤
            ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) ∧
          ∀ g ∉ bad, ∀ q ∈ ctorCell ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ g, ∀ q' : CTorV β,
            (∀ i, dist (q' i) (q i) ≤ C' * ((β : ℝ) ^ W) ^ (-10 : ℝ)) →
            ∀ κ : CTorCoding β q' (2 * W), κ.word.drop W = read g := by
  classical
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨c, C, hc, W₀, hW₀⟩ := ctor_window_a hW hP (C' + 1) (by linarith)
  refine ⟨c, C, hc, W₀, fun W hW => ?_⟩
  obtain ⟨E, hE, hread⟩ := hW₀ W hW
  choose! wf hwf using hread
  set N := ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ with hN
  set Q := (β : ℝ) ^ W with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  have hQ10 : 0 < Q ^ (10 : ℝ) := Real.rpow_pos_of_pos hQ0 _
  have hNQ : Q ^ (10 : ℝ) ≤ N := Nat.le_ceil _
  have hdist : (1 : ℝ) / N ≤ Q ^ (-10 : ℝ) := by
    rw [Real.rpow_neg hQ0.le, one_div]
    exact inv_anti₀ hQ10 hNQ
  refine ⟨fun g => if h : ∃ q, q ∈ ctorCell N g ∧ q ∉ E then wf h.choose else [],
    {g | ctorCell N g ⊆ E}, ?_, ?_⟩
  · refine (measure_mono ?_).trans hE
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨g, hg, hx⟩ := hx
    exact hg hx
  · intro g hg q hq q' hq' κ
    have h : ∃ q, q ∈ ctorCell N g ∧ q ∉ E := by
      simp only [Set.mem_ofPred_eq, Set.not_subset] at hg
      exact hg
    simp only [dif_pos h]
    refine hwf _ h.choose_spec.2 q' (fun i => ?_) κ
    calc dist (q' i) (h.choose i) ≤ dist (q' i) (q i) + dist (q i) (h.choose i) :=
          dist_triangle _ _ _
      _ ≤ C' * Q ^ (-10 : ℝ) + 1 / N :=
          add_le_add (hq' i) (ctorTor_cell_dist h.choose_spec.1 hq i)
      _ ≤ (C' + 1) * Q ^ (-10 : ℝ) := by linarith

/-- The last letter of the second half of a list of length `2u`. -/
theorem rgrid_getLast_drop (f : ℕ → ℕ) {u : ℕ} (hu : 1 ≤ u) :
    (((List.range (2 * u)).map f).drop u).getLast? = some (f (2 * u - 1)) := by
  rw [List.getLast?_drop, if_neg (by simp; omega), List.getLast?_map, List.getLast?_range,
    if_neg (by omega)]
  rfl

/-- Paper: c:window-reading for actual inputs: the coding of `p_{i+2u}(x)` from
`c:solenoid-code` has the genuine digit `e_i(x)` as the last letter of its window. -/
theorem rgrid_code_last (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    ∃ κ : CTorCoding β (torPt β (i + 2 * u) x) (2 * u),
      (κ.word.drop u).getLast? = some (digitAt β x i) := by
  obtain ⟨κ, hκ, -⟩ := (ctor_code_statement hP).1 x hx (i + 2 * u) (2 * u) (by omega)
  refine ⟨κ, ?_⟩
  rw [hκ, rgrid_getLast_drop _ hu]
  congr 2
  omega

/-- The reading of a good cell near `p_{i+2u}(x)`, `x ≥ 0`, ends with the digit `e_i(x)`. -/
theorem rgrid_read_digit (hP : IsPisot β) {N : ℕ} {C' : ℝ} {u : ℕ} (hu : 1 ≤ u)
    {read : (Fin (dimP β) → Fin N) → List ℕ} {g : Fin (dimP β) → Fin N} {q : CTorV β}
    (hgood : ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ C' * ((β : ℝ) ^ u) ^ (-10 : ℝ)) →
      ∀ κ : CTorCoding β q' (2 * u), κ.word.drop u = read g)
    {x : ℝ} (hx : 0 ≤ x) (i : ℕ)
    (hd : ∀ p, dist (torPt β (i + 2 * u) x p) (q p) ≤ C' * ((β : ℝ) ^ u) ^ (-10 : ℝ)) :
    (read g).getLast? = some (digitAt β x i) := by
  obtain ⟨κ, hκ⟩ := rgrid_code_last hP hx i hu
  rw [← hgood _ hd κ, hκ]

/-! ### The rank digits -/

/-- The greedy digits of the value of a word legal from the cap one are its digits. -/
theorem rgrid_digitAt_hornerR (hβ : 1 < β) {w : List ℕ} (hw : LegalFrom β 1 w) (i : ℕ) :
    digitAt β (hornerR β w) i = w.reverse.getD i 0 := by
  have hβ0 : 0 < β := by linarith
  set n := w.length with hn
  set Y := hornerR β w with hY
  have hY0 : 0 ≤ Y := hornerR_nonneg hβ0.le w
  have hcap := capAfter_mem w 1 one_pos le_rfl hw
  have hle := hornerR_add_capAfter_le hβ0.le w 1 hw
  have hYlt : Y < β ^ n := by rw [mul_one] at hle; linarith [hcap.1]
  rcases lt_or_ge i n with hi | hi
  · -- inside the word
    have hpos : 0 < β ^ n := pow_pos hβ0 _
    set s := Y / β ^ n with hs
    have hs0 : 0 ≤ s := div_nonneg hY0 hpos.le
    have h0 : β ^ w.length * s - hornerR β w = 0 := by
      rw [hs, ← hn, mul_div_cancel₀ _ hpos.ne']; ring
    obtain ⟨hdig, -⟩ := greedy_of_legal hβ w 1 s hs0 le_rfl hw (by rw [h0]) (by rw [h0]; exact hcap.1)
    have hK : Y < β ^ (n - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
    have hde := digitAt_eq hβ hY0 (K := n - 1) (i := i) (by omega) hK
    rw [← hde, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have h1 := hdig (n - 1 - i) (by omega)
    unfold dg at h1
    rw [← hs, h1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
    simp only [List.get_eq_getElem]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    congr 1
  · -- above the word
    have htop : topPlace β Y ≤ i := by
      refine le_trans (Nat.sInf_le ?_) hi
      show Y < β ^ n
      exact hYlt
    rw [digitAt_eq_zero hβ htop, List.getD_eq_default]
    rw [List.length_reverse]; omega

theorem rgrid_objOf_mem (hβ : 1 < β) {m : ℝ → ℕ} (hm : ∀ a ∈ caps β, 0 < m a) (v : ℕ) :
    (crankObjOf β m v).1.length = v + 1 ∧ LegalFrom β 1 (crankObjOf β m v).1 := by
  have h := crank_objOf_get hβ hm v
  obtain ⟨hlen, hleg, -, -⟩ := crank_mem (m := m) (v + 1) 1 _ (List.mem_of_getElem? h)
  exact ⟨hlen, hleg⟩

/-- Paper: c:rank-reading (proof): "The word of `Y(v)` is genuinely greedy": the rank digit
`d_i(v)` is the genuine greedy digit of `Y(v) = val(word of v)`. -/
theorem rgrid_rank_digit (hβ : 1 < β) {m : ℝ → ℕ} (hm : ∀ a ∈ caps β, 0 < m a) (v i : ℕ) :
    rankDigitAt β m v i = digitAt β (hornerR β (crankObjOf β m v).1) i := by
  rw [rgrid_digitAt_hornerR hβ (rgrid_objOf_mem hβ hm v).2]
  rfl

/-- Paper: (c:rank-displacement): `|Y(v) − v/c| ≤ C_d/c`. -/
theorem rgrid_rank_disp (hP : IsPisot β) {m : ℝ → ℕ} (hm : ∀ a ∈ caps β, 0 < m a) (c : Fld β)
    (hc : 0 < (c : ℝ)) (htr : CRankTrace β m c) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ v : ℕ,
      |hornerR β (crankObjOf β m v).1 - (v : ℝ) / (c : ℝ)| ≤ Cd / (c : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := htr
  obtain ⟨Cd, hCd, hdisp⟩ := crank_disp hP c (i₀ := i₀) hi₀
  refine ⟨Cd, hCd, fun v => ?_⟩
  have h := hdisp 1 (one_mem_caps β) (v + 1) v _ (crank_objOf_get hP.2.1 hm v)
  rw [le_div_iff₀ hc]
  calc |hornerR β (crankObjOf β m v).1 - (v : ℝ) / (c : ℝ)| * (c : ℝ)
      = |(v : ℝ) - (c : ℝ) * hornerR β (crankObjOf β m v).1| := by
        rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, ← abs_neg]
        congr 1; field_simp; ring
    _ ≤ Cd := h

/-! ### Distances of torus points and measurability of digits -/

theorem rgrid_dist_coe_le (a b : ℝ) :
    dist ((a : ℝ) : UnitAddCircle) ((b : ℝ) : UnitAddCircle) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have h0 := round_le (a - b) 0
  simpa using h0

/-- `dist(p_ℓ(x)_p, p_ℓ(y)_p) ≤ |x − y|β^{−ℓ}|η_p|`. -/
theorem rgrid_torPt_dist (hβ0 : 0 < β) (ℓ : ℕ) (x y : ℝ) (p : Fin (dimP β)) :
    dist (torPt β ℓ x p) (torPt β ℓ y p) ≤ |x - y| / β ^ ℓ * |eta β p| := by
  unfold torPt
  simp only [ctorProj, physPoint]
  refine (rgrid_dist_coe_le _ _).trans (le_of_eq ?_)
  have hpow : 0 < β ^ ℓ := pow_pos hβ0 _
  rw [show -(x / β ^ ℓ) * eta β p - -(y / β ^ ℓ) * eta β p = (y - x) / β ^ ℓ * eta β p by ring,
    abs_mul, abs_div, abs_of_pos hpow, abs_sub_comm]

theorem rgrid_betaMap_measurable (β : ℝ) : Measurable (betaMap β) := by
  unfold betaMap
  exact (measurable_const.mul measurable_id).sub
    (measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.mul measurable_id)))

/-- On `[0, β^h)` the digit `e_i(x)`, `i < h`, is the measurable function
`⌊βT^{h−1−i}(x/β^h)⌋`. -/
theorem rgrid_digitAt_eqOn (hβ : 1 < β) {h i : ℕ} (hi : i < h) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (β ^ h)) :
    digitAt β x i = ⌊β * (betaMap β)^[h - 1 - i] (x / β ^ h)⌋₊ := by
  have hK : x < β ^ (h - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]; exact hx.2
  rw [← digitAt_eq hβ hx.1 (K := h - 1) (by omega) hK, Nat.sub_add_cancel (by omega : 1 ≤ h)]

theorem rgrid_digit_fn_measurable (β : ℝ) (h j : ℕ) :
    Measurable fun x : ℝ => ((⌊β * (betaMap β)^[j] (x / β ^ h)⌋₊ : ℕ) : ℝ) := by
  refine measurable_from_top.comp (Nat.measurable_floor.comp ?_)
  exact measurable_const.mul (((rgrid_betaMap_measurable β).iterate j).comp
    (measurable_id.div_const _))

end GelfondSarnak.LocalLaws
