import GelfondSarnak.Morphic.PrimitiveUnique

/-!
# Uniform window frequencies of primitive nonerasing output systems

Paper, proof of `c:primitive-means` ("Each `q`-step product has uniformly positive entries
… Summable errors then force the range of `u_j` on each component to zero … In an arbitrary
interval the two incomplete end blocks cost `O(max L_j)`; junctions cost `O_F(1)` per block …
This proves convergence uniformly in its origin.").

For a primitive nonerasing presentation we reuse the boundary recursion of Master D
(`tendsto_pow_activeOsc`, Paper: d:tile-frequencies in the primitive case) and the
pointwise segment bounds `windowCount_seg_le` / `windowCount_seg_ge`
(`Morphic/PrimitiveUnique.lean`). Together they give: for every window predicate `Q` and
`ε > 0` there are `H₀` and `lo` such that for every point `x` of the orbit closure and every
`H ≥ H₀`, the normalized count of `Q`-windows starting in `[0, H)` lies in `[lo, lo + ε]`
(`cprim_window_band`). This is the uniform Cauchy property, uniformly in the point and so
uniformly in the origin of the interval.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Morphic GelfondSarnak.Morphic.MorphicPresentation

noncomputable section

/-- Uniform window band for primitive nonerasing presentations (proof of
Paper: c:primitive-means, "convergence uniformly in its origin"). -/
theorem cprim_window_band (P : MorphicPresentation) (hne : P.Nonerasing) (hprim : P.Primitive)
    (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∃ lo : ℝ, ∀ x : P.OrbitClosure, ∀ H : ℕ, H₀ ≤ H →
      lo ≤ (windowCount K Q (seg x.1 (H + K - 1)) : ℝ) / H ∧
      (windowCount K Q (seg x.1 (H + K - 1)) : ℝ) / H ≤ lo + ε := by
  obtain ⟨k, hk, hpr⟩ := hprim
  set R := P.pow k hk with hR
  have ha := P.pow_active hne hk hpr P.start P.start
  have hosc := P.tendsto_pow_activeOsc hne hk hpr K hK Q
  have hLtend : Tendsto (fun j => ((P.outWord (k * j)).length : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (P.unbounded.comp (tendsto_id.const_mul_atTop' (by omega)))
  have herr : Tendsto (fun j => R.activeOsc P.start ha K Q (j + 1) +
      K / ((P.outWord (k * j)).length : ℝ)) atTop (𝓝 0) := by
    have h1 := hosc.comp (tendsto_add_atTop_nat 1)
    have h2 := hLtend.const_div_atTop (K : ℝ)
    simpa using h1.add h2
  obtain ⟨j, hj, hjpos⟩ := ((herr.eventually (gt_mem_nhds (half_pos hε))).and
    (hLtend.eventually_gt_atTop 0)).exists
  set n := k * (j + 1) with hn
  set Lmin : ℝ := ((P.outWord (k * j)).length : ℝ) with hLmin
  have hL : ∀ c, Lmin ≤ (P.tile n c).length := by
    intro c
    have := P.tile_length_ge_outWord hne hpr (k * j) c
    rw [show k * j + k = n by rw [hn]; ring] at this
    exact Nat.cast_le.mpr this
  set mx := R.meanMax P.start ha K Q (j + 1) with hmx
  set mn := R.meanMin P.start ha K Q (j + 1) with hmn
  have hmax : ∀ c, P.tileMean K Q n c ≤ mx := by
    intro c
    exact (P.pow_tileMean k hk K Q (j + 1) c).symm.trans_le
      (R.tileMean_le_meanMax ha K Q (j + 1) (P.pow_active hne hk hpr P.start c))
  have hmin : ∀ c, mn ≤ P.tileMean K Q n c := by
    intro c
    exact (R.meanMin_le_tileMean ha K Q (j + 1) (P.pow_active hne hk hpr P.start c)).trans_eq
      (P.pow_tileMean k hk K Q (j + 1) c)
  have hmin0 : 0 ≤ mn :=
    Finset.le_inf' _ _ fun c _ => R.tileMean_nonneg K Q (j + 1) c
  have hmin1 : mn ≤ 1 :=
    (R.meanMin_le_tileMean ha K Q (j + 1) ha).trans
      (R.tileMean_le_one (P.pow_nonerasing hne k hk) K hK Q (j + 1) P.start)
  have hmax1 : mx ≤ 1 := by
    refine Finset.sup'_le _ _ fun c _ => ?_
    exact R.tileMean_le_one (P.pow_nonerasing hne k hk) K hK Q (j + 1) c
  have hosc' : R.activeOsc P.start ha K Q (j + 1) + K / Lmin < ε / 2 := hj
  have hoscdef : R.activeOsc P.start ha K Q (j + 1) = mx - mn := rfl
  have hKL0 : 0 ≤ (K : ℝ) / Lmin := div_nonneg (Nat.cast_nonneg _) hjpos.le
  have hLmin1 : 1 ≤ Lmin := by
    have h0 : (0 : ℝ) < ((P.outWord (k * j)).length : ℝ) := hjpos
    have : 0 < (P.outWord (k * j)).length := by exact_mod_cast h0
    have h1 : 1 ≤ (P.outWord (k * j)).length := this
    rw [hLmin]; exact_mod_cast h1
  have hKL1 : (K : ℝ) / Lmin ≤ K := div_le_self (Nat.cast_nonneg _) hLmin1
  set T : ℝ := (P.tileSum n : ℝ) with hT
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  set E : ℝ := ((K : ℝ) + 1) ^ 2 + 2 * T + K with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨⌈4 * E / ε⌉₊ + 1, mn - ε / 4, fun x H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hH0 : (0 : ℝ) < H := by linarith
  have hHE : 4 * E / ε ≤ H := by
    have h1 := Nat.le_ceil (4 * E / ε)
    have h2 : ((⌈4 * E / ε⌉₊ + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hH
    push_cast at h2
    linarith
  have hEH : E / H ≤ ε / 4 := by
    rw [div_le_iff₀ hH0]
    rw [div_le_iff₀ hε] at hHE
    linarith
  set L := H + K - 1 with hLdef
  have hLr : (L : ℝ) = H + K - 1 := by
    rw [hLdef, Nat.cast_sub (by omega)]; push_cast; ring
  have hup := P.windowCount_seg_le hne K hK Q n mx Lmin hmax hjpos hL x L
  have hlow := P.windowCount_seg_ge hne K hK Q n mn hmin0 hmin1 hmin x L
  set c := (windowCount K Q (seg x.1 L) : ℝ) with hc
  constructor
  · rw [le_div_iff₀ hH0]
    have h1 : mn * H ≤ mn * L := by
      apply mul_le_mul_of_nonneg_left _ hmin0
      rw [hLr]; have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have h2 : 2 * T ≤ ε / 4 * H := by
      have : 2 * T ≤ E := by rw [hE]; nlinarith
      rw [div_le_iff₀ hH0] at hEH
      linarith
    nlinarith
  · rw [div_le_iff₀ hH0]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hb0 : 0 ≤ mx + K / Lmin := by
      have : 0 ≤ mx := hmin0.trans (by linarith [hoscdef ▸ (show (0:ℝ) ≤ mx - mn from by
        have := R.meanMin_le_tileMean ha K Q (j + 1) ha
        have := R.tileMean_le_meanMax ha K Q (j + 1) ha
        linarith)])
      linarith
    have h1 : (mx + K / Lmin) * L = (mx + K / Lmin) * H + (mx + K / Lmin) * (K - 1) := by
      rw [hLr]; ring
    have h2 : (mx + K / Lmin) * (K - 1) ≤ (1 + K) * (K - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    have h3 : (1 + K) * (K - 1) + (2 * T + K) ≤ E := by rw [hE]; nlinarith
    have h4 : E ≤ ε / 4 * H := by
      rw [div_le_iff₀ hH0] at hEH
      linarith
    have h5 : (mx + K / Lmin) * H ≤ (mn + ε / 2) * H := by
      apply mul_le_mul_of_nonneg_right _ hH0.le
      linarith
    nlinarith

end

end GelfondSarnak.PisotNumeration
