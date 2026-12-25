import GelfondSarnak.Morphic.ModulusPair
import GelfondSarnak.Morphic.NeutralMultidepthProof

/-!
# Linearity in the end point and positivity

Paper, subsection d:returns, proof of Lemma d:local-modulus: "Approximate `J'` from inside and
outside by its depth-`l` cells. Their lengths differ by at most `2r₊Λ^{-l}`. At fixed `l`, all
cell integrals have the same scalar `ℓH_{S^{-l}z}(Λ^lt)` times their lengths, up to `o(1)`, by
the vector convergence above […]. Positivity and `l → ∞` give (d:local-modulus-eq)", and
"Thus `A(z) > 0`."

* `prefix_linear`: `t^{-θ}∫_0^{w−t}|ΔF| = w·h_{z,a₀}(t) + o(1)` for every end point
  `w ∈ [0, r_a]`;
* `ratio_pos`: `h_{z,a₀}(t) ≥ c > 0` at arbitrarily small `t`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

section Linear

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ}

/-- The normalized inner cell integral: `t^{-θ}·(cell term) = Λ^{-l}r_c·h_{S^{-l}z,c}(Λ^lt)`. -/
theorem cellTerm_norm (hG : D.GraphData a₀ Λ r ρ ζ v C₀) (l : ℕ) (z : Fin n → ℂ) {t : ℝ}
    (ht0 : 0 < t) (c : D.Letter) :
    (t ^ modExp Λ ρ)⁻¹ * D.cellTerm a₀ Λ r ρ ζ v l z t c =
      (Λ ^ l)⁻¹ * r c * D.hRat a₀ Λ r ρ ζ v c (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t) := by
  by_cases hc : D.Active a₀ c
  · have hrc := hG.perron.pos c hc
    have hT := pow_mul_rpow hG l ht0.le
    have hΛl : 0 < Λ ^ l := pow_pos hG.pos_Λ l
    have hρl : 0 < ρ ^ l := pow_pos hG.pos_ρ l
    have htθ : 0 < t ^ modExp Λ ρ := Real.rpow_pos_of_pos ht0 _
    unfold cellTerm hRat hNorm
    rw [if_pos hc, hT]
    field_simp
  · unfold cellTerm
    rw [if_neg hc, hG.perron.zero c hc]
    simp

theorem cellSum_norm (hG : D.GraphData a₀ Λ r ρ ζ v C₀) (l : ℕ) (a : D.Letter)
    (z : Fin n → ℂ) {t : ℝ} (ht0 : 0 < t) (j : ℕ) :
    (t ^ modExp Λ ρ)⁻¹ * D.cellSum a₀ Λ r ρ ζ v l a z t j =
      ∑ c, (((D.letterIter l a).take j).count c : ℝ) *
        ((Λ ^ l)⁻¹ * r c * D.hRat a₀ Λ r ρ ζ v c (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t)) := by
  unfold cellSum
  rw [D.sum_map_eq_sum_count_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← cellTerm_norm hG l z ht0 c]
  ring

theorem sum_count_take (hG : D.GraphData a₀ Λ r ρ ζ v C₀) (l : ℕ) (a : D.Letter) (j : ℕ) :
    ∑ c, (((D.letterIter l a).take j).count c : ℝ) * ((Λ ^ l)⁻¹ * r c) =
      D.cutPt Λ r l a j := by
  unfold cutPt
  rw [D.rowVal_prefixRow_eq, D.sum_map_eq_sum_count_real, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- A nonnegative combination of values within `η` of `X₀` (on the active letters). -/
theorem abs_comb_sub_le {a₀ : D.Letter} {w X : D.Letter → ℝ} {X₀ η : ℝ} (hw : ∀ c, 0 ≤ w c)
    (hp : ∀ c, ¬ D.Active a₀ c → w c = 0) (hX : ∀ c, D.Active a₀ c → |X c - X₀| ≤ η) :
    |∑ c, w c * X c - (∑ c, w c) * X₀| ≤ (∑ c, w c) * η := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw c)]
  by_cases hc : D.Active a₀ c
  · exact mul_le_mul_of_nonneg_left (hX c hc) (hw c)
  · rw [hp c hc, zero_mul, zero_mul]

theorem comb_ge {a₀ : D.Letter} {w X : D.Letter → ℝ} {lo : ℝ} (hw : ∀ c, 0 ≤ w c)
    (hp : ∀ c, ¬ D.Active a₀ c → w c = 0) (hX : ∀ c, D.Active a₀ c → lo ≤ X c) :
    (∑ c, w c) * lo ≤ ∑ c, w c * X c := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : D.Active a₀ c
  · exact mul_le_mul_of_nonneg_left (hX c hc) (hw c)
  · rw [hp c hc, zero_mul, zero_mul]

/-- `t^{1−θ} → 0`. -/
theorem exists_rpow_small (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {c : ℝ} (hc : 0 < c) :
    ∃ τ > 0, ∀ t, 0 < t → t < τ → (t ^ modExp Λ ρ)⁻¹ * t < c := by
  have hθ1 := modExp_lt_one hG
  have hp : 0 < 1 - modExp Λ ρ := by linarith
  refine ⟨c ^ (1 - modExp Λ ρ)⁻¹, Real.rpow_pos_of_pos hc _, fun t ht0 ht => ?_⟩
  have e : (t ^ modExp Λ ρ)⁻¹ * t = t ^ (1 - modExp Λ ρ) := by
    rw [Real.rpow_sub ht0, Real.rpow_one]
    ring
  rw [e]
  have h := Real.rpow_lt_rpow ht0.le ht hp
  rwa [← Real.rpow_mul hc.le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at h

/-- The weighted sum of the ratios at `(S^{-l}z, Λ^lt)` is within `η` of the ratio of `a₀`. -/
theorem abs_wsum_sub_le (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    (l : ℕ) {X : D.Letter → ℝ} {η : ℝ} (hX : ∀ c, D.Active a₀ c → |X c - X a₀| ≤ η) :
    |∑ c, D.wgt Λ r l a c * X c - X a₀| ≤ η := by
  have h := abs_comb_sub_le (w := D.wgt Λ r l a) (wgt_nonneg hG ha l)
    (fun c hc => wgt_passive hG l a hc) hX
  rwa [sum_wgt hG ha l, one_mul, one_mul] at h

set_option maxHeartbeats 1000000 in
/-- Paper, proof of Lemma d:local-modulus: for every end point `w ∈ [0, r_a]`,
`t^{-θ}∫_0^{w−t}|F(x+t) − F(x)|dx − w·h_{z,a₀}(t) → 0` as `t ↓ 0` (inner approximation by the
depth-`l` cells, the vector convergence of the ratios and `l → ∞`). -/
theorem prefix_linear (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ r a) :
    ∀ ε > 0, ∃ τ > 0, ∀ t, 0 < t → t < τ →
      |(t ^ modExp Λ ρ)⁻¹ * (∫ x in (0 : ℝ)..(w - t), D.incrG a₀ Λ r ρ ζ v a z t x) -
        w * D.hRat a₀ Λ r ρ ζ v a₀ z t| ≤ ε := by
  intro ε hε
  have hP := hG.perron
  have hΛ1 := hP.one_lt
  have hΛ0 := hG.pos_Λ
  set K := D.gBound ρ C₀ v with hKdef
  have hK : 0 ≤ K := gBound_nonneg hG.one_lt
  set θ := modExp Λ ρ with hθdef
  obtain ⟨U, τU, hτU, hΛτU, hUb⟩ := hRat_bounded hG
  have hτU_le : ∀ b, D.Active a₀ b → τU ≤ r b := fun b hb => by
    have := hΛτU b hb
    have : τU ≤ Λ * τU := le_mul_of_one_le_left hτU.le hΛ1.le
    linarith
  have hU0 : 0 ≤ U := by
    have h1 := hRat_nonneg hG hG.self (z := z) (half_pos hτU) (by
      linarith [hτU_le a₀ hG.self])
    exact h1.trans (hUb z hz _ (half_pos hτU) (by linarith) a₀ hG.self)
  set rmax : ℝ := ∑ c, |r c| + 1 with hrmax_def
  have hrmax : ∀ c, r c ≤ rmax := fun c => by
    have := (le_abs_self (r c)).trans
      (Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c))
    linarith
  have hrmax0 : 0 < rmax := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => abs_nonneg (r c)
    linarith
  have hra₀ := hP.pos a₀ hG.self
  -- the case `w = 0`
  rcases hw0.lt_or_eq with hw0 | hw0
  swap
  · subst hw0
    obtain ⟨τq, hτq, hq⟩ := exists_rpow_small hG (c := ε / (2 * K + 1)) (by positivity)
    refine ⟨τq, hτq, fun t ht0 ht => ?_⟩
    have hint := integral_incrG_le hP hG.one_lt hG.unit hG.err ha hz (t := t)
      (show -t ≤ 0 by linarith)
    have hint0 := integral_incrG_nonneg (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ)
      (v := v) (a := a) (z := z) (t := t) (show -t ≤ 0 by linarith)
    simp only [zero_sub, zero_mul, sub_zero]
    rw [intervalIntegral.integral_symm, mul_neg, abs_neg,
      abs_mul, abs_of_pos (inv_pos.2 (Real.rpow_pos_of_pos ht0 _)), abs_of_nonneg hint0]
    have hqt := hq t ht0 ht
    rw [lt_div_iff₀ (by positivity)] at hqt
    have := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 (Real.rpow_nonneg ht0.le θ))
    have h2 : (t ^ θ)⁻¹ * (2 * K * (0 - -t)) = 2 * K * ((t ^ θ)⁻¹ * t) := by ring
    rw [h2] at this
    have h3 : 0 ≤ (t ^ θ)⁻¹ * t := mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg ht0.le θ)) ht0.le
    have h4 : 2 * K * ((t ^ θ)⁻¹ * t) ≤ (2 * K + 1) * ((t ^ θ)⁻¹ * t) :=
      mul_le_mul_of_nonneg_right (by linarith) h3
    linarith
  -- the depth `l`
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (8 * rmax * U / ε + 1) hΛ1
  have hΛl : 0 < Λ ^ l := pow_pos hΛ0 l
  have hlU : (Λ ^ l)⁻¹ * rmax * U ≤ ε / 8 := by
    have h1 : 8 * rmax * U / ε < Λ ^ l := by linarith
    rw [div_lt_iff₀ hε] at h1
    rw [show (Λ ^ l)⁻¹ * rmax * U = rmax * U / Λ ^ l by ring,
      div_le_div_iff₀ hΛl (by norm_num)]
    linarith
  -- the oscillation
  obtain ⟨τη, hτη, hosc⟩ := osc_small hG (ε / (8 * rmax)) (by positivity)
  -- the crossing terms
  set La : ℝ := ((D.letterIter l a).length : ℝ) with hLa
  set L₀ : ℝ := ((D.letterIter l a₀).length : ℝ) with hL₀
  set Cq : ℝ := (La + 1) * (2 * K) + rmax * ((L₀ + 1) * (2 * K)) / r a₀ + 1 with hCq
  have hLa0 : 0 ≤ La := Nat.cast_nonneg _
  have hL₀0 : 0 ≤ L₀ := Nat.cast_nonneg _
  have hCq0 : 0 < Cq := by positivity
  obtain ⟨τq, hτq, hq⟩ := exists_rpow_small hG (c := ε / (8 * Cq)) (by positivity)
  refine ⟨min (min (τU / Λ ^ l) (τη / Λ ^ l)) (min w (min (ε / (8 * (U + 1))) τq)),
    by positivity, fun t ht0 ht => ?_⟩
  have ht1 : t < τU / Λ ^ l := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t < τη / Λ ^ l := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t < w := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t < ε / (8 * (U + 1)) :=
    ht.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht5 : t < τq :=
    ht.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set T := Λ ^ l * t with hTdef
  have hT0 : 0 < T := mul_pos hΛl ht0
  have hTU : T ≤ τU := by
    rw [lt_div_iff₀ hΛl] at ht1
    rw [hTdef]
    linarith
  have hTη : T < τη := by
    rw [lt_div_iff₀ hΛl] at ht2
    rw [hTdef]
    linarith
  have hdepth : ∀ b, D.Active a₀ b → Λ ^ l * t ≤ r b := fun b hb =>
    hTU.trans (hτU_le b hb)
  set z' := rotZ ζ (-(l : ℤ)) z with hz'
  have hz'Z : z' ∈ orbitZ ζ := rotZ_mem_orbitZ hG.unit _ hz
  set X : D.Letter → ℝ := fun c => D.hRat a₀ Λ r ρ ζ v c z' T with hX
  have hXU : ∀ c, D.Active a₀ c → X c ≤ U := fun c hc => hUb z' hz'Z T hT0 hTU c hc
  have hX0 : ∀ c, D.Active a₀ c → 0 ≤ X c := fun c hc =>
    hRat_nonneg hG hc hT0 (hTU.trans (hτU_le c hc))
  have hXη : ∀ c, D.Active a₀ c → |X c - X a₀| ≤ ε / (8 * rmax) := fun c hc =>
    abs_le.2 ⟨by linarith [hosc z' hz'Z T hT0 hTη a₀ c hG.self hc],
      hosc z' hz'Z T hT0 hTη c a₀ hc hG.self⟩
  have hq' := hq t ht0 ht5
  set q := (t ^ θ)⁻¹ * t with hqdef
  have hq0 : 0 ≤ q := mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg ht0.le θ)) ht0.le
  have hqC : Cq * q ≤ ε / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hq'
    linarith
  -- the ratio of `a₀` at `(z, t)` and at `(z', T)`
  have hrec := hRat_rec hG hG.self l hz ht0 hdepth
  have hws := abs_wsum_sub_le hG hG.self l hXη
  have hmX : |D.hRat a₀ Λ r ρ ζ v a₀ z t - X a₀| ≤
      ε / (8 * rmax) + (L₀ + 1) * (2 * K) * q / r a₀ := by
    have := abs_sub_le (D.hRat a₀ Λ r ρ ζ v a₀ z t)
      (∑ c, D.wgt Λ r l a₀ c * X c) (X a₀)
    have e : ((D.letterIter l a₀).length + 1 : ℝ) * (2 * D.gBound ρ C₀ v) *
        ((t ^ modExp Λ ρ)⁻¹ * t) / r a₀ = (L₀ + 1) * (2 * K) * q / r a₀ := by
      rw [hL₀, hKdef, hqdef, hθdef]
    rw [e] at hrec
    linarith
  -- the cell of `w − t`
  have hu0 : 0 ≤ w - t := by linarith
  have hu1 : w - t < r a := by linarith
  obtain ⟨b, hjb, hb, hjlo, hjhi⟩ := cellIdx_spec hP ha l (mul_nonneg hΛl.le hu0)
    (mul_lt_mul_of_pos_left hu1 hΛl)
  set j := D.cellIdx a₀ r l a (Λ ^ l * (w - t)) with hjdef
  have hcut0 : D.cutPt Λ r l a j ≤ w - t := by
    unfold cutPt
    rw [div_le_iff₀ hΛl]
    linarith
  have hcut1 : w - t ≤ D.cutPt Λ r l a (j + 1) := by
    rw [cutPt_succ hjb, le_div_iff₀ hΛl]
    linarith
  have hcutlo : w - t - (Λ ^ l)⁻¹ * rmax ≤ D.cutPt Λ r l a j := by
    have : w - t < D.cutPt Λ r l a j + (Λ ^ l)⁻¹ * r b := by
      unfold cutPt
      rw [show D.rowVal (D.prefixRow l a j) r / Λ ^ l + (Λ ^ l)⁻¹ * r b =
        (D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l by field_simp, lt_div_iff₀ hΛl]
      linarith
    have := mul_le_mul_of_nonneg_left (hrmax b) (inv_nonneg.2 hΛl.le)
    linarith
  have hcut_nn : 0 ≤ D.cutPt Λ r l a j :=
    div_nonneg (by
      rw [D.rowVal_prefixRow_eq]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact hP.nonneg c) hΛl.le
  have hjlt : j < (D.letterIter l a).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hjb
    cases hjb
  obtain ⟨hpart1, hpart2⟩ := partial_integral_bounds hP hG.one_lt hG.unit hG.err ha l hz
    ht0.le hdepth hjb hcut0 hcut1
  -- normalize
  have htθ : 0 < t ^ θ := Real.rpow_pos_of_pos ht0 θ
  set I := ∫ x in (0 : ℝ)..(w - t), D.incrG a₀ Λ r ρ ζ v a z t x with hI
  have hS := cellSum_norm hG l a z ht0 j
  have hcellb := cellTerm_norm hG l z ht0 b
  set Wsum := ∑ c, (((D.letterIter l a).take j).count c : ℝ) *
    ((Λ ^ l)⁻¹ * r c * D.hRat a₀ Λ r ρ ζ v c z' T) with hWsum
  have hP1 : Wsum ≤ (t ^ θ)⁻¹ * I := by
    rw [← hS]
    exact mul_le_mul_of_nonneg_left hpart1 (inv_nonneg.2 htθ.le)
  have hP2 : (t ^ θ)⁻¹ * I ≤ Wsum + (La + 1) * (2 * K) * q + (Λ ^ l)⁻¹ * rmax * U := by
    have h := mul_le_mul_of_nonneg_left hpart2 (inv_nonneg.2 htθ.le)
    rw [mul_add, mul_add, hS, hcellb] at h
    have hjL : (j : ℝ) + 1 ≤ La + 1 := by
      have : (j : ℝ) < La := by rw [hLa]; exact_mod_cast hjlt
      linarith
    have h1 : (t ^ θ)⁻¹ * ((j + 1) * (2 * K * t)) ≤ (La + 1) * (2 * K) * q := by
      have : (t ^ θ)⁻¹ * ((j + 1) * (2 * K * t)) = ((j : ℝ) + 1) * (2 * K) * q := by
        rw [hqdef]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjL (by positivity)) hq0
    have h2 : (Λ ^ l)⁻¹ * r b * D.hRat a₀ Λ r ρ ζ v b z' (Λ ^ l * t) ≤ (Λ ^ l)⁻¹ * rmax * U := by
      have hXb := hXU b hb
      have hX0b := hX0 b hb
      have hrb := hP.pos b hb
      have : (Λ ^ l)⁻¹ * r b ≤ (Λ ^ l)⁻¹ * rmax :=
        mul_le_mul_of_nonneg_left (hrmax b) (inv_nonneg.2 hΛl.le)
      calc (Λ ^ l)⁻¹ * r b * X b ≤ (Λ ^ l)⁻¹ * rmax * X b :=
            mul_le_mul_of_nonneg_right this hX0b
        _ ≤ (Λ ^ l)⁻¹ * rmax * U :=
            mul_le_mul_of_nonneg_left hXb (by positivity)
    linarith
  -- `Wsum ≈ e_j·X a₀`
  have hWX : |Wsum - D.cutPt Λ r l a j * X a₀| ≤ D.cutPt Λ r l a j * (ε / (8 * rmax)) := by
    have h := abs_comb_sub_le (D := D) (a₀ := a₀)
      (w := fun c => (((D.letterIter l a).take j).count c : ℝ) * ((Λ ^ l)⁻¹ * r c))
      (X := X) (X₀ := X a₀) (η := ε / (8 * rmax))
      (fun c => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (inv_nonneg.2 hΛl.le)
        (hP.nonneg c)))
      (fun c hc => by simp [hP.zero c hc]) hXη
    rw [sum_count_take hG l a j] at h
    have e : ∑ c, (((D.letterIter l a).take j).count c : ℝ) * ((Λ ^ l)⁻¹ * r c) * X c = Wsum :=
      Finset.sum_congr rfl fun c _ => by rw [hX]; ring
    rw [e] at h
    exact h
  -- collect
  have hej : D.cutPt Λ r l a j ≤ rmax := by linarith [hrmax a]
  have hXa₀ := hXU a₀ hG.self
  have hXa₀' := hX0 a₀ hG.self
  have hwr : w ≤ rmax := hw1.trans (hrmax a)
  have hr8 : rmax * (ε / (8 * rmax)) = ε / 8 := by field_simp
  have k1 : D.cutPt Λ r l a j * (ε / (8 * rmax)) ≤ ε / 8 :=
    hr8 ▸ mul_le_mul_of_nonneg_right hej (by positivity)
  have k2 : w * (ε / (8 * rmax)) ≤ ε / 8 :=
    hr8 ▸ mul_le_mul_of_nonneg_right hwr (by positivity)
  have k3 : w * ((L₀ + 1) * (2 * K) * q / r a₀) ≤ ε / 8 := by
    have : w * ((L₀ + 1) * (2 * K) * q / r a₀) ≤ rmax * ((L₀ + 1) * (2 * K) * q / r a₀) :=
      mul_le_mul_of_nonneg_right hwr (by positivity)
    have h2 : rmax * ((L₀ + 1) * (2 * K) * q / r a₀) ≤ Cq * q := by
      rw [hCq]
      have : rmax * ((L₀ + 1) * (2 * K) * q / r a₀) =
          rmax * ((L₀ + 1) * (2 * K)) / r a₀ * q := by ring
      rw [this]
      have : 0 ≤ (La + 1) * (2 * K) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  have k4 : (La + 1) * (2 * K) * q ≤ ε / 8 := by
    have : (La + 1) * (2 * K) * q ≤ Cq * q := by
      rw [hCq]
      have : 0 ≤ rmax * ((L₀ + 1) * (2 * K)) / r a₀ := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  have k5 : t * U ≤ ε / 8 := by
    rw [lt_div_iff₀ (by positivity)] at ht4
    have : t * U ≤ t * (U + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    linarith
  -- `|e_j − w| ≤ t + Λ^{-l}r₊`
  have hejw1 : D.cutPt Λ r l a j ≤ w := by linarith
  have hd : |(t ^ θ)⁻¹ * I - w * D.hRat a₀ Λ r ρ ζ v a₀ z t| ≤
      ((La + 1) * (2 * K) * q + (Λ ^ l)⁻¹ * rmax * U) +
        D.cutPt Λ r l a j * (ε / (8 * rmax)) + (t + (Λ ^ l)⁻¹ * rmax) * U +
          w * (ε / (8 * rmax) + (L₀ + 1) * (2 * K) * q / r a₀) := by
    have a1 : |(t ^ θ)⁻¹ * I - Wsum| ≤ (La + 1) * (2 * K) * q + (Λ ^ l)⁻¹ * rmax * U := by
      rw [abs_le]
      constructor <;> linarith
    have a3 : |(D.cutPt Λ r l a j - w) * X a₀| ≤ (t + (Λ ^ l)⁻¹ * rmax) * U := by
      rw [abs_mul, abs_of_nonneg hXa₀']
      have : |D.cutPt Λ r l a j - w| ≤ t + (Λ ^ l)⁻¹ * rmax := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul this hXa₀ hXa₀' (by positivity)
    have a4 : |w * (X a₀ - D.hRat a₀ Λ r ρ ζ v a₀ z t)| ≤
        w * (ε / (8 * rmax) + (L₀ + 1) * (2 * K) * q / r a₀) := by
      rw [abs_mul, abs_of_nonneg hw0.le, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hmX hw0.le
    have e : (t ^ θ)⁻¹ * I - w * D.hRat a₀ Λ r ρ ζ v a₀ z t =
        ((t ^ θ)⁻¹ * I - Wsum) + (Wsum - D.cutPt Λ r l a j * X a₀) +
          (D.cutPt Λ r l a j - w) * X a₀ + w * (X a₀ - D.hRat a₀ Λ r ρ ζ v a₀ z t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add a1 hWX)) a3)) a4
  rw [hI] at hd
  refine hd.trans ?_
  have : (t + (Λ ^ l)⁻¹ * rmax) * U = t * U + (Λ ^ l)⁻¹ * rmax * U := by ring
  rw [this]
  have := mul_add w (ε / (8 * rmax)) ((L₀ + 1) * (2 * K) * q / r a₀)
  linarith

/-- A return segment `e u e` sits in every deep image `σ^N(c)` of every active letter; the graph
difference at its two ends bounds `∫|ΔF_{z,c}|` at the step `D₀Λ^{-N}`, `D₀ = (wordRow eu)·r`. -/
theorem pair_lower (hG : D.GraphData a₀ Λ r ρ ζ v C₀)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {e : D.Letter} {u : List D.Letter} (he : D.Active a₀ e)
    (hleg : D.Legal a₀ (e :: u ++ [e])) :
    ∃ n₀ : ℕ, ∀ N, n₀ < N → ∀ c, D.Active a₀ c → ∀ z ∈ orbitZ ζ,
      r e / Λ ^ N * ((ρ ^ N)⁻¹ * |D.valQ v (D.wordRow (e :: u)) (rotZ ζ (-(N : ℤ)) z)|) ≤
        D.fullInt a₀ Λ r ρ ζ v c z ((∑ x, (D.wordRow (e :: u) x : ℝ) * r x) / Λ ^ N) := by
  obtain ⟨n₀, hn₀⟩ := D.legal_infix_letterIter hG.dec.2.1 hleg
  refine ⟨n₀, fun N hN c hc z hz => ?_⟩
  obtain ⟨pre, post, hsplit⟩ := hn₀ N hN c hc
  have hLeq : D.letterIter N c = pre ++ (e :: u) ++ e :: post := by
    rw [← hsplit]
    simp
  have hi : (D.letterIter N c)[pre.length]? = some e := by
    rw [hLeq]
    simp
  have hi' : (D.letterIter N c)[pre.length + (u.length + 1)]? = some e := by
    rw [hLeq, List.append_assoc, List.getElem?_append_right (by omega)]
    rw [show pre.length + (u.length + 1) - pre.length = (e :: u).length by simp]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have ht' : (D.letterIter N c).take (pre.length + (u.length + 1)) = pre ++ e :: u := by
    rw [hLeq]
    exact List.take_left' (by simp)
  have ht : (D.letterIter N c).take pre.length = pre := by
    rw [hLeq, List.append_assoc]
    exact List.take_left' rfl
  have hrow : ∀ x, (D.prefixRow N c (pre.length + (u.length + 1)) x : ℝ) -
      D.prefixRow N c pre.length x = (D.wordRow (e :: u) x : ℝ) := fun x => by
    unfold prefixRow wordRow
    rw [ht', ht, List.count_append]
    push_cast
    ring
  have hU : D.wordRow (e :: u) ∈ D.returnSpace a₀ :=
    Submodule.subset_span ⟨e, u, he, hleg, rfl⟩
  have h := fullInt_pair_ge hG heig hc hi hi' he hU hrow hz
  have hD : D.rowVal (D.prefixRow N c (pre.length + (u.length + 1))) r -
      D.rowVal (D.prefixRow N c pre.length) r = ∑ x, (D.wordRow (e :: u) x : ℝ) * r x := by
    unfold rowVal
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← sub_mul, hrow x]
  rwa [hD] at h

set_option maxHeartbeats 1000000 in
/-- Paper, proof of Lemma d:local-modulus: "Thus `A(z) > 0`": if a return row `V` has
`Vg(z) ≠ 0`, then `h_{z,a₀}(t) ≥ κ > 0` at arbitrarily small `t` (the return pair in every
depth-`N` cell, the recurrence `S^{-L}z → z` and the inner cells of `[0, r_{a₀} − t]`). -/
theorem ratio_pos (hG : D.GraphData a₀ Λ r ρ ζ v C₀)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {V : D.Letter → ℚ} (hV : V ∈ D.returnRows a₀)
    (hVz : D.valQ v V z ≠ 0) :
    ∃ κ > 0, ∀ τ > 0, ∃ t, 0 < t ∧ t < τ ∧ κ ≤ D.hRat a₀ Λ r ρ ζ v a₀ z t := by
  obtain ⟨e, u, he, hleg, rfl⟩ := hV
  have hP := hG.perron
  have hΛ1 := hP.one_lt
  have hΛ0 := hG.pos_Λ
  have hρ0 := hG.pos_ρ
  have hζ := hG.unit
  have hra₀ := hP.pos a₀ hG.self
  set V := D.wordRow (e :: u) with hVdef
  set β := |D.valQ v V z| with hβ
  have hβ0 : 0 < β := abs_pos.2 hVz
  obtain ⟨n₀, hpair⟩ := pair_lower hG heig he hleg
  obtain ⟨U, τU, hτU, hΛτU, -⟩ := hRat_bounded hG
  have hτU_le : ∀ b, D.Active a₀ b → τU ≤ r b := fun b hb => by
    have := hΛτU b hb
    have : τU ≤ Λ * τU := le_mul_of_one_le_left hτU.le hΛ1.le
    linarith
  set rmax : ℝ := ∑ c, |r c| + 1 with hrmax_def
  have hrmax : ∀ c, r c ≤ rmax := fun c => by
    have := (le_abs_self (r c)).trans
      (Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c))
    linarith
  have hrmax0 : 0 < rmax := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => abs_nonneg (r c)
    linarith
  -- the length `D₀` of the return segment
  set D₀ := ∑ x, (V x : ℝ) * r x with hD₀def
  have hD₀ : 0 < D₀ := by
    have hnn : ∀ x, 0 ≤ (V x : ℝ) * r x := fun x =>
      mul_nonneg (by simp only [hVdef, wordRow]; positivity) (hP.nonneg x)
    have hVe : (1 : ℝ) ≤ (V e : ℝ) := by
      have : (V e : ℝ) = ((u.count e : ℕ) : ℝ) + 1 := by
        simp only [hVdef, wordRow, List.count_cons_self]
        push_cast
        ring
      rw [this]
      have := (Nat.cast_nonneg (u.count e) : (0 : ℝ) ≤ _)
      linarith
    have h1 := Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ e)
    have h2 : 0 < (V e : ℝ) * r e := mul_pos (by linarith) (hP.pos e he)
    rw [hD₀def]
    linarith
  -- continuity of `Vg` at `z`
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 (D.continuous_valQ v V) z (β / 2)
    (by positivity)
  -- the depth `N` of the return pair
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (D₀ / τU) hΛ1
  set N := n₀ + 1 + N₁ with hNdef
  have hNn : n₀ < N := by omega
  have hΛN : 0 < Λ ^ N := pow_pos hΛ0 N
  set T := D₀ / Λ ^ N with hTdef
  have hT0 : 0 < T := div_pos hD₀ hΛN
  have hTτ : T ≤ τU := by
    have h1 : Λ ^ N₁ ≤ Λ ^ N := pow_le_pow_right₀ hΛ1.le (by omega)
    have h2 : D₀ / τU < Λ ^ N := hN₁.trans_le h1
    rw [div_lt_iff₀ hτU] at h2
    rw [hTdef, div_le_iff₀ hΛN]
    linarith
  have hTr : T ≤ rmax := hTτ.trans ((hτU_le a₀ hG.self).trans (hrmax a₀))
  -- the constants
  set m : ℝ := r e / Λ ^ N * ((ρ ^ N)⁻¹ * (β / 2)) with hmdef
  have hm0 : 0 < m := by
    have := hP.pos e he
    positivity
  have hTθ : 0 < T ^ modExp Λ ρ := Real.rpow_pos_of_pos hT0 _
  set c₁ : ℝ := (T ^ modExp Λ ρ)⁻¹ * m / rmax with hc₁def
  have hc₁ : 0 < c₁ := by positivity
  have hc₁r : c₁ * rmax = (T ^ modExp Λ ρ)⁻¹ * m := by
    rw [hc₁def]
    exact div_mul_cancel₀ _ hrmax0.ne'
  refine ⟨c₁ / 2, half_pos hc₁, fun τ hτ => ?_⟩
  -- the depth `l`
  obtain ⟨l₀, hl₀⟩ := pow_unbounded_of_one_lt (4 * rmax / r a₀ + T / τ) hΛ1
  obtain ⟨L, hLL, hLret⟩ := exists_large_return hζ (ε := δ / 2) (by positivity) (N + l₀)
  set l := L - N with hldef
  have hNl : N + l = L := by omega
  have hΛl : 0 < Λ ^ l := pow_pos hΛ0 l
  have hll₀ : Λ ^ l₀ ≤ Λ ^ l := pow_le_pow_right₀ hΛ1.le (by omega)
  have hl1 : 4 * rmax / r a₀ < Λ ^ l := by
    have := hl₀.trans_le hll₀
    have : 0 ≤ T / τ := by positivity
    linarith
  have hl2 : T / τ < Λ ^ l := by
    have := hl₀.trans_le hll₀
    have : 0 ≤ 4 * rmax / r a₀ := by positivity
    linarith
  set t := T / Λ ^ l with htdef
  have ht0 : 0 < t := div_pos hT0 hΛl
  have hΛt : Λ ^ l * t = T := by rw [htdef]; field_simp
  have htτ : t < τ := by
    rw [div_lt_iff₀ hτ] at hl2
    rw [htdef, div_lt_iff₀ hΛl]
    linarith
  have hlr : (Λ ^ l)⁻¹ * rmax ≤ r a₀ / 4 := by
    rw [div_lt_iff₀ hra₀] at hl1
    rw [inv_mul_eq_div, div_le_iff₀ hΛl]
    linarith
  have htr : t ≤ (Λ ^ l)⁻¹ * rmax := by
    rw [htdef, inv_mul_eq_div]
    gcongr
  refine ⟨t, ht0, htτ, ?_⟩
  -- the recurrence `S^{-L}z ≈ z`
  set z' := rotZ ζ (-(l : ℤ)) z with hz'
  have hz'Z : z' ∈ orbitZ ζ := rotZ_mem_orbitZ hζ _ hz
  have hval : β / 2 ≤ |D.valQ v V (rotZ ζ (-(N : ℤ)) z')| := by
    have e1 : rotZ ζ (-(N : ℤ)) z' = rotZ ζ (-(L : ℤ)) z := by
      rw [hz', rotZ_rotZ hζ]
      congr 1
      omega
    rw [e1]
    have hd : dist (rotZ ζ (-(L : ℤ)) z) z < δ := by
      rw [dist_eq_norm]
      exact (norm_rotZ_sub_le hζ (by positivity) hLret hz).trans_lt (by linarith)
    have h1 := hcont _ hd
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (D.valQ v V z) (D.valQ v V (rotZ ζ (-(L : ℤ)) z))
    rw [abs_sub_comm (D.valQ v V z)] at h2
    linarith
  -- the lower bound in every active letter at `(z', T)`
  have hX : ∀ c, D.Active a₀ c → c₁ ≤ D.hRat a₀ Λ r ρ ζ v c z' T := fun c hc => by
    have hp := hpair N hNn c hc z' hz'Z
    have hm : m ≤ D.fullInt a₀ Λ r ρ ζ v c z' T := by
      refine le_trans ?_ hp
      rw [hmdef]
      have := hP.pos e he
      gcongr
    unfold hRat hNorm
    rw [le_div_iff₀ (hP.pos c hc)]
    have h1 : c₁ * r c ≤ c₁ * rmax := mul_le_mul_of_nonneg_left (hrmax c) hc₁.le
    have h2 : (T ^ modExp Λ ρ)⁻¹ * m ≤ (T ^ modExp Λ ρ)⁻¹ * D.fullInt a₀ Λ r ρ ζ v c z' T :=
      mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hTθ.le)
    linarith
  -- the inner cells of `[0, r_{a₀} − t]`
  have hdepth : ∀ b, D.Active a₀ b → Λ ^ l * t ≤ r b := fun b hb => by
    rw [hΛt]
    exact hTτ.trans (hτU_le b hb)
  have htra : t < r a₀ := by linarith
  obtain ⟨b, hjb, hb, hjlo, hjhi⟩ := cellIdx_spec hP hG.self l
    (mul_nonneg hΛl.le (show (0 : ℝ) ≤ r a₀ - t by linarith))
    (mul_lt_mul_of_pos_left (show r a₀ - t < r a₀ by linarith) hΛl)
  set j := D.cellIdx a₀ r l a₀ (Λ ^ l * (r a₀ - t)) with hjdef
  have hcut0 : D.cutPt Λ r l a₀ j ≤ r a₀ - t := by
    unfold cutPt
    rw [div_le_iff₀ hΛl]
    linarith
  have hcutlo : r a₀ - t - (Λ ^ l)⁻¹ * rmax ≤ D.cutPt Λ r l a₀ j := by
    have : r a₀ - t < D.cutPt Λ r l a₀ j + (Λ ^ l)⁻¹ * r b := by
      unfold cutPt
      rw [show D.rowVal (D.prefixRow l a₀ j) r / Λ ^ l + (Λ ^ l)⁻¹ * r b =
        (D.rowVal (D.prefixRow l a₀ j) r + r b) / Λ ^ l by field_simp, lt_div_iff₀ hΛl]
      linarith
    have := mul_le_mul_of_nonneg_left (hrmax b) (inv_nonneg.2 hΛl.le)
    linarith
  have hcut_nn : 0 ≤ D.cutPt Λ r l a₀ j :=
    div_nonneg (by
      rw [D.rowVal_prefixRow_eq]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact hP.nonneg c) hΛl.le
  have hjlt : j < (D.letterIter l a₀).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hjb
    cases hjb
  have hpre := (prefix_integral_bounds hP hG.one_lt hζ hG.err hG.self l hz ht0.le hdepth j
    hjlt.le).1
  have hmono := integral_incrG_mono hP hG.one_lt hζ hG.err hG.self hz (t := t) (c := 0)
    (u := 0) le_rfl hcut_nn hcut0
  have hfull : D.cellSum a₀ Λ r ρ ζ v l a₀ z t j ≤ D.fullInt a₀ Λ r ρ ζ v a₀ z t :=
    hpre.trans hmono
  -- normalize
  have htθ : 0 < t ^ modExp Λ ρ := Real.rpow_pos_of_pos ht0 _
  have hS := cellSum_norm hG l a₀ z ht0 j
  rw [hΛt] at hS
  have hcomb := comb_ge (D := D) (a₀ := a₀)
    (w := fun c => (((D.letterIter l a₀).take j).count c : ℝ) * ((Λ ^ l)⁻¹ * r c))
    (X := fun c => D.hRat a₀ Λ r ρ ζ v c z' T) (lo := c₁)
    (fun c => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (inv_nonneg.2 hΛl.le) (hP.nonneg c)))
    (fun c hc => by simp [hP.zero c hc]) hX
  rw [sum_count_take hG l a₀ j] at hcomb
  have e2 : ∑ c, (((D.letterIter l a₀).take j).count c : ℝ) * ((Λ ^ l)⁻¹ * r c) *
      D.hRat a₀ Λ r ρ ζ v c z' T =
      ∑ c, (((D.letterIter l a₀).take j).count c : ℝ) *
        ((Λ ^ l)⁻¹ * r c * D.hRat a₀ Λ r ρ ζ v c z' T) :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [e2, ← hS] at hcomb
  have hcut2 : r a₀ / 2 ≤ D.cutPt Λ r l a₀ j := by linarith
  unfold hRat hNorm
  rw [le_div_iff₀ hra₀]
  have h1 : c₁ / 2 * r a₀ ≤ D.cutPt Λ r l a₀ j * c₁ := by
    have := mul_le_mul_of_nonneg_right hcut2 hc₁.le
    linarith
  have h2 : (t ^ modExp Λ ρ)⁻¹ * D.cellSum a₀ Λ r ρ ζ v l a₀ z t j ≤
      (t ^ modExp Λ ρ)⁻¹ * D.fullInt a₀ Λ r ρ ζ v a₀ z t :=
    mul_le_mul_of_nonneg_left hfull (inv_nonneg.2 htθ.le)
  linarith

end Linear

end MorphicPresentation

end

end GelfondSarnak.Morphic
