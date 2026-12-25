import GelfondSarnak.Morphic.ModulusRatios
import GelfondSarnak.Morphic.NeutralLower
import GelfondSarnak.Morphic.ReturnPrefixError

/-!
# A return pair bounds the modulus from below

Paper, subsection d:returns, Lemma d:prefix-graphs: "At equal local coordinates in two
occurrences of the same type, their difference is `ρ^{-l}Vg(S^{-l}z)`, where `V` is the
difference of the two prefix rows", and the proof of Lemma d:local-modulus: "At displacement
`u = Λ^{-s}Vr > 0`, Lemma d:prefix-graphs makes `H_{z',a}(u)` bounded below […], by integrating
over the first of these equal-type cells."

* `valQ_vecMul_rho`, `valQ_iter_rho`: (d:return-eigen) iterated on the return space,
  `(UM^m)g(w) = ρ^mUg(S^mw)`;
* `nval_pair_sub`, `graphF_pair_sub`: the difference at equal local coordinates;
* `fullInt_pair_ge`: the lower bound of the full-interval integral at the displacement
  of the pair.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

/-- `(UM)g(w) = ρUg(Sw)` on the return space. -/
theorem valQ_vecMul_rho {a₀ : D.Letter} {n : ℕ} {ρ : ℝ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀) (w : Fin n → ℂ) :
    D.valQ v (Matrix.vecMul U D.incidenceQ) w = ρ * D.valQ v U (rotZ ζ 1 w) := by
  have h := D.defQ_returnSpace hζ heig hU (rotZ ζ 1 w)
  unfold defQ prefixDefect at h
  beta_reduce at h
  rw [rotZ_rotZ hζ, show (-1 : ℤ) + 1 = 0 by norm_num] at h
  have h0 : rotZ ζ 0 w = w := by
    funext i
    simp [rotZ]
  rw [h0] at h
  unfold valQ
  simp only [D.cast_vecMul_incidenceQ_real]
  linarith

/-- (d:return-eigen) iterated: `(UM^m)g(w) = ρ^mUg(S^mw)` on the return space, with `M^m` as
letter counts of `σ^m`. -/
theorem valQ_iter_rho {a₀ : D.Letter} {n : ℕ} {ρ : ℝ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c) :
    ∀ (m : ℕ) (U : D.Letter → ℚ), U ∈ D.returnSpace a₀ → ∀ w : Fin n → ℂ,
      ∑ e, (∑ b, (U b : ℝ) * ((D.letterIter m b).count e : ℝ)) * gCol v w e =
        ρ ^ m * D.valQ v U (rotZ ζ (m : ℤ) w) := by
  intro m
  induction m with
  | zero =>
    intro U _ w
    have h0 : ∀ b, D.letterIter 0 b = [b] := fun b => rfl
    have hr : rotZ ζ ((0 : ℕ) : ℤ) w = w := by
      funext i
      simp [rotZ]
    rw [hr, pow_zero, one_mul]
    unfold valQ
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [h0, List.count_singleton, beq_iff_eq]
    push_cast
    simp
  | succ m ih =>
    intro U hU w
    have hK : ∀ b e, ((D.letterIter (m + 1) b).count e : ℝ) =
        ∑ d, (D.incidence b d : ℝ) * ((D.letterIter m d).count e : ℝ) := by
      intro b e
      rw [D.letterIter_add m 1 b, List.count_flatMap, Nat.cast_list_sum, List.map_map,
        D.sum_map_eq_sum_count_real, D.letterIter_one]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [incidence]
    have hin : ∀ e, ∑ b, (U b : ℝ) * ((D.letterIter (m + 1) b).count e : ℝ) =
        ∑ d, ((Matrix.vecMul U D.incidenceQ d : ℚ) : ℝ) * ((D.letterIter m d).count e : ℝ) := by
      intro e
      simp only [hK, D.cast_vecMul_incidenceQ_real, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [hin]
    rw [ih _ (D.vecMul_mem_returnSpace hU) w, valQ_vecMul_rho hζ heig hU, rotZ_rotZ hζ]
    rw [show ((1 : ℤ) + (m : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, pow_succ]
    ring

/-- Counts of the concatenated depth-`h` images of a prefix. -/
theorem count_flatMap_take (h s : ℕ) (a : D.Letter) (i : ℕ) (e : D.Letter) :
    ((((D.letterIter s a).take i).flatMap (D.letterIter h)).count e : ℝ) =
      ∑ b, (D.prefixRow s a i b : ℝ) * ((D.letterIter h b).count e : ℝ) := by
  rw [List.count_flatMap, Nat.cast_list_sum, List.map_map, D.sum_map_eq_sum_count_real]
  rfl

section Pair

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ}

/-- The normalized values at equal local coordinates of two occurrences of the same letter. -/
theorem nval_pair_sub (hG : D.GraphData a₀ Λ r ρ ζ v C₀)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {a : D.Letter} (ha : D.Active a₀ a) {s i₁ i₂ : ℕ} {c : D.Letter}
    (h₁ : (D.letterIter s a)[i₁]? = some c) (h₂ : (D.letterIter s a)[i₂]? = some c)
    (hc : D.Active a₀ c) {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀)
    (hrow : ∀ e, (D.prefixRow s a i₂ e : ℝ) - D.prefixRow s a i₁ e = U e) (h : ℕ)
    (z : Fin n → ℂ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < r c) :
    D.nval a₀ Λ r ρ ζ v (h + s) a z ((D.rowVal (D.prefixRow s a i₂) r + y) / Λ ^ s) -
        D.nval a₀ Λ r ρ ζ v (h + s) a z ((D.rowVal (D.prefixRow s a i₁) r + y) / Λ ^ s) =
      (ρ ^ s)⁻¹ * D.valQ v U (rotZ ζ (-(s : ℤ)) z) := by
  have hP := hG.perron
  have hΛ := hP.pos_Λ
  have hΛh : 0 < Λ ^ h := pow_pos hΛ h
  have hρ0 := hG.pos_ρ
  have hx : ∀ w t : ℝ, Λ ^ (h + s) * ((w + t) / Λ ^ s) = Λ ^ h * w + Λ ^ h * t := by
    intro w t
    rw [pow_add]
    field_simp
  have hc₁ := cellIdx_in_block hP ha h₁ hc h (y := Λ ^ h * y) (mul_nonneg hΛh.le hy0)
    (mul_lt_mul_of_pos_left hy1 hΛh)
  have hc₂ := cellIdx_in_block hP ha h₂ hc h (y := Λ ^ h * y) (mul_nonneg hΛh.le hy0)
    (mul_lt_mul_of_pos_left hy1 hΛh)
  have hlen : D.cellIdx a₀ r h c (Λ ^ h * y) ≤ (D.letterIter h c).length := by
    obtain ⟨β, hj, -, -, -⟩ := cellIdx_spec hP hc h (mul_nonneg hΛh.le hy0)
      (mul_lt_mul_of_pos_left hy1 hΛh)
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  unfold nval
  rw [hx, hx, hc₁, hc₂]
  unfold prefVal
  set J := D.cellIdx a₀ r h c (Λ ^ h * y)
  set g := gCol v (rotZ ζ (-((h + s : ℕ) : ℤ)) z) with hg
  have e1 : ∀ (J₁ J₂ J0 : ℕ),
      (∑ e, ((D.prefixRow (h + s) a J₂ e : ℝ) - D.prefixRow (h + s) a J0 e) * g e) -
        (∑ e, ((D.prefixRow (h + s) a J₁ e : ℝ) - D.prefixRow (h + s) a J0 e) * g e) =
      ∑ e, ((D.prefixRow (h + s) a J₂ e : ℝ) - D.prefixRow (h + s) a J₁ e) * g e := by
    intro J₁ J₂ J0
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [← mul_sub, e1]
  have hdiff : ∀ e, ((D.prefixRow (h + s) a (D.blockStart h s a i₂ + J) e : ℝ) -
      D.prefixRow (h + s) a (D.blockStart h s a i₁ + J) e) =
      ∑ b, (U b : ℝ) * ((D.letterIter h b).count e : ℝ) := by
    intro e
    rw [D.block_prefixRow h₂ hlen, D.block_prefixRow h₁ hlen]
    push_cast
    rw [count_flatMap_take, count_flatMap_take]
    have : ∀ b, (U b : ℝ) = (D.prefixRow s a i₂ b : ℝ) - D.prefixRow s a i₁ b :=
      fun b => (hrow b).symm
    simp only [this, sub_mul, Finset.sum_sub_distrib]
    ring
  simp only [hdiff]
  rw [valQ_iter_rho hG.unit heig h U hU, rotZ_rotZ hG.unit]
  have hrot : ((h : ℤ) + -((h + s : ℕ) : ℤ)) = -(s : ℤ) := by push_cast; ring
  rw [hrot, pow_add]
  field_simp

/-- Paper, Lemma d:prefix-graphs, last assertion: at equal local coordinates in two
occurrences of the same type the graphs differ by `ρ^{-s}Vg(S^{-s}z)`. -/
theorem graphF_pair_sub (hG : D.GraphData a₀ Λ r ρ ζ v C₀)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {a : D.Letter} (ha : D.Active a₀ a) {s i₁ i₂ : ℕ} {c : D.Letter}
    (h₁ : (D.letterIter s a)[i₁]? = some c) (h₂ : (D.letterIter s a)[i₂]? = some c)
    (hc : D.Active a₀ c) {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀)
    (hrow : ∀ e, (D.prefixRow s a i₂ e : ℝ) - D.prefixRow s a i₁ e = U e)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < r c) :
    D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow s a i₂) r + y) / Λ ^ s) -
        D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow s a i₁) r + y) / Λ ^ s) =
      (ρ ^ s)⁻¹ * D.valQ v U (rotZ ζ (-(s : ℤ)) z) := by
  have hP := hG.perron
  have hΛs : 0 < Λ ^ s := pow_pos hP.pos_Λ s
  have hdom : ∀ {i : ℕ}, (D.letterIter s a)[i]? = some c →
      0 ≤ (D.rowVal (D.prefixRow s a i) r + y) / Λ ^ s ∧
        (D.rowVal (D.prefixRow s a i) r + y) / Λ ^ s < r a := by
    intro i hi
    have hend := cell_end_le hP ha hi
    have hs0 : 0 ≤ D.rowVal (D.prefixRow s a i) r := by
      rw [D.rowVal_prefixRow_eq]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact hP.nonneg c
    refine ⟨div_nonneg (by linarith) hΛs.le, ?_⟩
    rw [div_lt_iff₀ hΛs]
    linarith
  have t1 := (tendsto_nval hP hG.one_lt hG.unit hG.err ha hz (hdom h₂).1 (hdom h₂).2).comp
    (tendsto_add_atTop_nat s)
  have t2 := (tendsto_nval hP hG.one_lt hG.unit hG.err ha hz (hdom h₁).1 (hdom h₁).2).comp
    (tendsto_add_atTop_nat s)
  refine tendsto_nhds_unique (t1.sub t2) ?_
  refine tendsto_const_nhds.congr fun h => ?_
  exact (nval_pair_sub hG heig ha h₁ h₂ hc hU hrow h z hy0 hy1).symm

/-- Paper, proof of Lemma d:local-modulus: integrating over the first cell of the pair, at the
displacement `u = Λ^{-s}(P₂ − P₁)r` of the pair,
`∫_0^{r_a−u}|ΔF| ≥ Λ^{-s}r_c·ρ^{-s}|Vg(S^{-s}z)|`. -/
theorem fullInt_pair_ge (hG : D.GraphData a₀ Λ r ρ ζ v C₀)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {a : D.Letter} (ha : D.Active a₀ a) {s i₁ i₂ : ℕ} {c : D.Letter}
    (h₁ : (D.letterIter s a)[i₁]? = some c) (h₂ : (D.letterIter s a)[i₂]? = some c)
    (hc : D.Active a₀ c) {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀)
    (hrow : ∀ e, (D.prefixRow s a i₂ e : ℝ) - D.prefixRow s a i₁ e = U e)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) :
    r c / Λ ^ s * ((ρ ^ s)⁻¹ * |D.valQ v U (rotZ ζ (-(s : ℤ)) z)|) ≤
      D.fullInt a₀ Λ r ρ ζ v a z
        ((D.rowVal (D.prefixRow s a i₂) r - D.rowVal (D.prefixRow s a i₁) r) / Λ ^ s) := by
  have hP := hG.perron
  have hΛs : 0 < Λ ^ s := pow_pos hP.pos_Λ s
  set s₁ := D.rowVal (D.prefixRow s a i₁) r with hs₁
  set s₂ := D.rowVal (D.prefixRow s a i₂) r with hs₂
  set u := (s₂ - s₁) / Λ ^ s with hu
  have hs0 : ∀ i, 0 ≤ D.rowVal (D.prefixRow s a i) r := fun i => by
    rw [D.rowVal_prefixRow_eq]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact hP.nonneg c
  have hend₂ := cell_end_le hP ha h₂
  have hrc := hP.pos c hc
  have hle1 : s₁ / Λ ^ s ≤ (s₁ + r c) / Λ ^ s := div_le_div_of_nonneg_right (by linarith) hΛs.le
  have hle2 : (s₁ + r c) / Λ ^ s ≤ r a - u := by
    rw [hu, le_sub_iff_add_le, ← add_div, div_le_iff₀ hΛs]
    linarith
  have hmono := integral_incrG_mono (t := u) hP hG.one_lt hG.unit hG.err ha hz
    (div_nonneg (hs0 i₁) hΛs.le) hle1 hle2
  have hconst : ∫ x in (s₁ / Λ ^ s)..((s₁ + r c) / Λ ^ s), D.incrG a₀ Λ r ρ ζ v a z u x =
      ∫ x in (s₁ / Λ ^ s)..((s₁ + r c) / Λ ^ s),
        (ρ ^ s)⁻¹ * |D.valQ v U (rotZ ζ (-(s : ℤ)) z)| := by
    rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx1 : s₁ / Λ ^ s < x := hx.1
    have hx2 : x < (s₁ + r c) / Λ ^ s := hx.2
    rw [div_lt_iff₀ hΛs] at hx1
    rw [lt_div_iff₀ hΛs] at hx2
    set y := Λ ^ s * x - s₁ with hy
    have hy0 : 0 < y := by rw [hy]; linarith
    have hy1 : y < r c := by rw [hy]; linarith
    have ex : x = (s₁ + y) / Λ ^ s := by rw [hy]; field_simp; ring
    have exu : x + u = (s₂ + y) / Λ ^ s := by rw [hy, hu]; field_simp; ring
    have hdom1 : 0 ≤ x := by rw [ex]; exact div_nonneg (by linarith [hs0 i₁]) hΛs.le
    have hdom2 : x < r a := by
      have := cell_end_le hP ha h₁
      rw [ex, div_lt_iff₀ hΛs]
      linarith
    have hdom3 : 0 ≤ x + u := by rw [exu]; exact div_nonneg (by linarith [hs0 i₂]) hΛs.le
    have hdom4 : x + u < r a := by
      rw [exu, div_lt_iff₀ hΛs]
      linarith
    unfold incrG
    rw [graphG_of_mem hdom3 hdom4, graphG_of_mem hdom1 hdom2, exu, ex,
      graphF_pair_sub hG heig ha h₁ h₂ hc hU hrow hz hy0.le hy1, abs_mul,
      abs_of_pos (inv_pos.2 (pow_pos hG.pos_ρ s))]
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold fullInt
  have e : (s₁ + r c) / Λ ^ s - s₁ / Λ ^ s = r c / Λ ^ s := by ring
  rw [e] at hmono
  exact hmono

end Pair

end MorphicPresentation

end

end GelfondSarnak.Morphic
