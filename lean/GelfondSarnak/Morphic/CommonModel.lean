import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import GelfondSarnak.Morphic.PointLimits
import GelfondSarnak.Morphic.TwistRestoration
import GelfondSarnak.Morphic.FlatSpectrum

/-!
# The common model of `d:weight-spectrum` at height one

Paper, proof of Theorem `d:weight-spectrum`, subsection "A common model and removal of a moving
twist":

"For every `c > 0` take simultaneous limits of normalized samples `1 ≤ n ≤ cN_j`, recording
height `x = n/N_j`, all residues of `n`, and all two-sided affine-array coordinates
`a_j(dn+r), u_j(dn+r), z_j(dn+r)`, where `z_j(n) = n^{it_j}`, `d ≥ 1`, `r ∈ ℤ`. Use zero at
nonpositive arguments. [...] Height is uniform on `[0,c]` [...]. The shift `S` increments the
affine argument by `d` and residues by one, leaving height fixed. It is invertible and preserves
`η_c`; before the limit height changes by `1/N_j` and only endpoints are lost. [...] Let `A, Z`
be the coordinates of `a_j(n), z_j(n)`."

and equation (d:phase-coordinate): "In the common model at `c = 1`, `SZ = exp(iτ/x) Z`,
`|Z| = 1`. For `n ≥ δN_j`, this follows from `t_j log(1+1/n) = t_j/n + O_δ(N_j^{-1})`; let
`δ ↓ 0`."

This file constructs the model at `c = 1`: the space `ModelPt` (height, the residue of `n`
modulo every `q+1` recorded by the root of unity `e(n/(q+1))`, and the affine arrays of `a_j`,
`u_j`, `z_j` indexed by `(d, r)` for the argument `(d+1)n + r`), the shift `modelShift`, the
sample points `modelPoint`, existence of limits, invariance, the uniform height law, the phase
coordinate, and the identification of `ZA` with the original coordinate (equality of all
autocorrelations with the weight limit). Together these give an `IsTwistModel`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-! ### The space and the shift -/

/-- Index `(d, r)` of an affine-array coordinate, standing for the argument `(d+1) n + r`. -/
abbrev AffIdx : Type := ℕ × ℤ

/-- Points of the common model: height, residue phases `e(n/(q+1))`, and the affine arrays of
`a_j`, `u_j`, `z_j`. -/
abbrev ModelPt : Type := ℝ × (ℕ → ℂ) × (AffIdx → ℂ) × (AffIdx → ℂ) × (AffIdx → ℂ)

/-- The shift of an affine array: the argument `(d+1)n + r` moves to `(d+1)(n+1) + r`. -/
def affShift (α : AffIdx → ℂ) : AffIdx → ℂ := fun i => α (i.1, i.2 + ((i.1 : ℤ) + 1))

@[fun_prop]
theorem continuous_affShift : Continuous affShift :=
  continuous_pi fun _ => continuous_apply _

theorem affShift_iterate_apply (α : AffIdx → ℂ) (k : ℕ) (i : AffIdx) :
    (affShift^[k] α) i = α (i.1, i.2 + (k : ℤ) * ((i.1 : ℤ) + 1)) := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [affShift]
    congr 2
    push_cast
    ring

/-- The shift `S` of the model: height fixed, residues incremented, affine arguments moved. -/
def modelShift (ω : ModelPt) : ModelPt :=
  (ω.1, fun q => ω.2.1 q * rootQ (q + 1), affShift ω.2.2.1, affShift ω.2.2.2.1,
    affShift ω.2.2.2.2)

theorem continuous_modelShift : Continuous modelShift := by
  unfold modelShift
  refine continuous_fst.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_
    (Continuous.prodMk ?_ ?_)))
  · exact continuous_pi fun q =>
      ((continuous_apply q).comp (continuous_fst.comp continuous_snd)).mul continuous_const
  · exact continuous_affShift.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact continuous_affShift.comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  · exact continuous_affShift.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

theorem modelShift_iterate_fst (ω : ModelPt) (k : ℕ) : (modelShift^[k] ω).1 = ω.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

theorem modelShift_iterate_a (ω : ModelPt) (k : ℕ) :
    (modelShift^[k] ω).2.2.1 = affShift^[k] ω.2.2.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem modelShift_iterate_z (ω : ModelPt) (k : ℕ) :
    (modelShift^[k] ω).2.2.2.2 = affShift^[k] ω.2.2.2.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-! ### Arrays and sample points -/

/-- `z(m) = m^{it} = exp(i t log m)`. -/
def zArr (t : ℝ) (m : ℕ) : ℂ := Complex.exp (((t * Real.log m : ℝ) : ℂ) * Complex.I)

/-- `a(m) = u(m) m^{-it}`. -/
def aArr (u : ℕ → ℂ) (t : ℝ) (m : ℕ) : ℂ :=
  u m * Complex.exp (((-(t * Real.log m) : ℝ) : ℂ) * Complex.I)

theorem norm_zArr (t : ℝ) (m : ℕ) : ‖zArr t m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_aArr_le {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (t : ℝ) (m : ℕ) : ‖aArr u t m‖ ≤ 1 := by
  rw [aArr, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hu m

theorem zArr_mul_aArr (u : ℕ → ℂ) (t : ℝ) (m : ℕ) : zArr t m * aArr u t m = u m := by
  rw [zArr, aArr, mul_left_comm, ← Complex.exp_add]
  have : ((t * Real.log m : ℝ) : ℂ) * Complex.I + ((-(t * Real.log m) : ℝ) : ℂ) * Complex.I =
      0 := by push_cast; ring
  rw [this, Complex.exp_zero, mul_one]

/-- The affine array of `b` at the sample `n`: `(d, r) ↦ b((d+1)n + r)`, zero at nonpositive
arguments. -/
def affArr (b : ℕ → ℂ) (n : ℕ) : AffIdx → ℂ :=
  fun i => extendByZero b (((i.1 : ℤ) + 1) * n + i.2)

theorem affShift_affArr (b : ℕ → ℂ) (n : ℕ) : affShift (affArr b n) = affArr b (n + 1) := by
  funext i
  simp only [affShift, affArr]
  congr 1
  push_cast
  ring

theorem norm_extendByZero_le {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n, ‖b n‖ ≤ C) (m : ℤ) :
    ‖extendByZero b m‖ ≤ C := by
  unfold extendByZero
  split_ifs
  · exact hb _
  · simpa using hC

theorem affArr_zero_nat (b : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    affArr b n (0, (r : ℤ)) = b (n + r) := by
  have e : (((0 : ℕ) : ℤ) + 1) * (n : ℤ) + (r : ℤ) = ((n + r : ℕ) : ℤ) := by push_cast; ring
  have hpos : (0 : ℤ) < ((n + r : ℕ) : ℤ) := by omega
  simp only [affArr]
  rw [e, extendByZero, if_pos hpos, Int.toNat_natCast]

/-- The sample point of the model at `n` for the `j`-th data: height `n/N_j`, residue phases,
and the affine arrays of `a_j = u_j n^{-it_j}`, `u_j`, `z_j = n^{it_j}`. -/
def modelPoint (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j n : ℕ) : ModelPt :=
  ((n : ℝ) / N j, fun q => rootQ (q + 1) ^ n, affArr (aArr (u j) (t j)) n, affArr (u j) n,
    affArr (zArr (t j)) n)

theorem modelShift_modelPoint (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j n : ℕ) :
    modelShift (modelPoint N u t j n) = ((n : ℝ) / N j, (modelPoint N u t j (n + 1)).2) := by
  simp only [modelShift, modelPoint, affShift_affArr, pow_succ]

/-! ### Compactness -/

/-- The compact box of points with height in `[0, c]` and all other coordinates in the unit
disc. -/
def modelBox (c : ℝ) : Set ModelPt :=
  Set.Icc 0 c ×ˢ (Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1) ×ˢ
    (Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1) ×ˢ
    (Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1) ×ˢ
    (Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1)

theorem isCompact_modelBox (c : ℝ) : IsCompact (modelBox c) :=
  isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
    ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
    ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _))))

theorem affArr_mem_ball {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (n : ℕ) :
    affArr b n ∈ Set.univ.pi fun _ : AffIdx => Metric.closedBall (0 : ℂ) 1 :=
  fun i _ => mem_closedBall_zero_iff.mpr (norm_extendByZero_le zero_le_one hb _)

theorem modelPoint_mem_modelBox {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} (t : ℕ → ℝ)
    (hb : ∀ j n, ‖u j n‖ ≤ 1) {c : ℝ} {j n : ℕ} (hc : (n : ℝ) / N j ≤ c) :
    modelPoint N u t j n ∈ modelBox c := by
  refine ⟨⟨show (0 : ℝ) ≤ (n : ℝ) / N j by positivity, hc⟩, fun q _ => ?_,
    affArr_mem_ball (norm_aArr_le (hb j) _) n,
    affArr_mem_ball (hb j) n, affArr_mem_ball (fun m => (norm_zArr _ m).le) n⟩
  show rootQ (q + 1) ^ n ∈ Metric.closedBall (0 : ℂ) 1
  rw [mem_closedBall_zero_iff, norm_pow, norm_rootQ, one_pow]

theorem modelShift_mem_modelBox {c : ℝ} {ω : ModelPt} (hω : ω ∈ modelBox c) :
    modelShift ω ∈ modelBox c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hω
  refine ⟨h1, fun q _ => ?_, fun i _ => h3 _ (Set.mem_univ _), fun i _ => h4 _ (Set.mem_univ _),
    fun i _ => h5 _ (Set.mem_univ _)⟩
  have := h2 q (Set.mem_univ _)
  show ω.2.1 q * rootQ (q + 1) ∈ Metric.closedBall (0 : ℂ) 1
  rw [mem_closedBall_zero_iff] at this ⊢
  rw [norm_mul, norm_rootQ, mul_one]
  exact this

theorem modelBox_mono {c c' : ℝ} (h : c ≤ c') : modelBox c ⊆ modelBox c' :=
  fun _ hω => ⟨⟨hω.1.1, hω.1.2.trans h⟩, hω.2⟩

/-! ### Limits and invariance -/

/-- `ξ` is a common model at height one: the limit of the empirical measures of the samples
`1 ≤ n ≤ N_j`. -/
def IsModelLimit (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (ξ : Measure ModelPt) : Prop :=
  IsPointLimit N (modelPoint N u t) ξ

/-- Existence of the common model along a subsequence (compactness). -/
theorem exists_modelLimit (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (hN1 : ∀ j, 1 ≤ N j)
    (hb : ∀ j n, ‖u j n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : Measure ModelPt,
      IsModelLimit (fun j => N (φ j)) (fun j => u (φ j)) (fun j => t (φ j)) ξ := by
  have hmem : ∀ j, ∀ n ∈ Finset.Icc 1 (N j), modelPoint N u t j n ∈ modelBox 1 := by
    intro j n hn
    refine modelPoint_mem_modelBox t hb ?_
    have hn' := (Finset.mem_Icc.mp hn).2
    have hNj : (0 : ℝ) < N j := by exact_mod_cast hN1 j
    rw [div_le_one hNj]
    exact_mod_cast hn'
  obtain ⟨φ, hφ, ξ, hξ⟩ := exists_pointLimit N (modelPoint N u t) (isCompact_modelBox 1) hmem hN1
  exact ⟨φ, hφ, ξ, hξ⟩

theorem IsModelLimit.comp {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {ξ : Measure ModelPt}
    (h : IsModelLimit N u t ξ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsModelLimit (fun j => N (φ j)) (fun j => u (φ j)) (fun j => t (φ j)) ξ :=
  ⟨h.1, fun f => (h.2 f).comp hφ.tendsto_atTop⟩

/-- Entourages of `ℝ × β` contain all pairs with close first and equal second components. -/
theorem exists_dist_of_mem_uniformity_prod {β : Type*} [UniformSpace β]
    {U : Set ((ℝ × β) × (ℝ × β))} (hU : U ∈ uniformity (ℝ × β)) :
    ∃ δ > 0, ∀ a b : ℝ × β, |a.1 - b.1| < δ → a.2 = b.2 → (a, b) ∈ U := by
  rw [uniformity_prod, Filter.mem_inf_iff] at hU
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hU
  obtain ⟨V₁, hV₁, hsub₁⟩ := Filter.mem_comap.mp ht₁
  obtain ⟨V₂, hV₂, hsub₂⟩ := Filter.mem_comap.mp ht₂
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.mp hV₁
  refine ⟨δ, hδ, fun a b hab heq => ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
  · show (a.1, b.1) ∈ V₁
    exact hδV (by rw [Real.dist_eq]; exact hab)
  · show (a.2, b.2) ∈ V₂
    rw [heq]
    exact refl_mem_uniformity hV₂

/-- The common model is `S`-invariant: "before the limit height changes by `1/N_j` and only
endpoints are lost". -/
theorem IsModelLimit.measurePreserving {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) (hb : ∀ j n, ‖u j n‖ ≤ 1) : MeasurePreserving modelShift ξ ξ := by
  refine IsPointLimit.measurePreserving h hN hN1 continuous_modelShift fun f => ?_
  have hNpos : ∀ j, (0 : ℝ) < N j := fun j => by exact_mod_cast hN1 j
  refine eventually_norm_sub_le_of_uniform (isCompact_modelBox 2) f
    (W := fun j => Finset.Icc 1 (N j)) (x := fun j n => modelShift (modelPoint N u t j n))
    (y := fun j n => modelPoint N u t j (n + 1)) ?_ ?_ ?_
  · intro j n hn
    refine modelBox_mono (by norm_num : (1 : ℝ) ≤ 2) (modelShift_mem_modelBox
      (modelPoint_mem_modelBox t hb ?_))
    rw [div_le_one (hNpos j)]
    exact_mod_cast (Finset.mem_Icc.mp hn).2
  · intro j n hn
    refine modelPoint_mem_modelBox t hb ?_
    rw [div_le_iff₀ (hNpos j)]
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ N j + 1 := by
      have := (Finset.mem_Icc.mp hn).2
      push_cast; exact_mod_cast Nat.add_le_add_right this 1
    have h2 : (1 : ℝ) ≤ N j := by exact_mod_cast hN1 j
    linarith
  · intro U hU
    obtain ⟨δ, hδ, hδU⟩ := exists_dist_of_mem_uniformity_prod hU
    have hlim : Tendsto (fun j => 1 / (N j : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hN
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with j hj n _
    refine hδU _ _ ?_ ?_
    · rw [modelShift_modelPoint]
      show |(n : ℝ) / N j - ((n + 1 : ℕ) : ℝ) / N j| < δ
      have e : (n : ℝ) / N j - ((n + 1 : ℕ) : ℝ) / N j = -(1 / N j) := by push_cast; ring
      rw [e, abs_neg, abs_of_pos (by have := hNpos j; positivity)]
      exact hj
    · rw [modelShift_modelPoint]

/-! ### The height law -/

/-- At most `N(β − α) + 1` of the points `n/N`, `1 ≤ n ≤ N`, lie in `(α, β)`. -/
theorem card_filter_Icc_div_le (N : ℕ) (hN : 1 ≤ N) {α β : ℝ} (hαβ : α ≤ β) :
    (((Finset.Icc 1 N).filter fun n : ℕ => α < (n : ℝ) / N ∧ (n : ℝ) / N < β).card : ℝ) ≤
      N * (β - α) + 1 := by
  set S := (Finset.Icc 1 N).filter fun n : ℕ => α < (n : ℝ) / N ∧ (n : ℝ) / N < β with hSdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (N : ℝ) * (β - α) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hαβ)
    linarith
  · have hsub : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun n hn =>
      Finset.mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have h₀ := ((Finset.mem_filter.mp (S.min'_mem hS)).2).1
    have h₁ := ((Finset.mem_filter.mp (S.max'_mem hS)).2).2
    have hle : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
    have hdiff : ((S.max' hS : ℕ) : ℝ) - (S.min' hS : ℕ) < N * (β - α) := by
      have : ((S.max' hS : ℕ) : ℝ) / N - ((S.min' hS : ℕ) : ℝ) / N < β - α := by linarith
      rw [← sub_div, div_lt_iff₀ hNpos] at this
      linarith
    have e : ((S.max' hS + 1 - S.min' hS : ℕ) : ℝ) =
        ((S.max' hS : ℕ) : ℝ) - (S.min' hS : ℕ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    calc (S.card : ℝ) ≤ ((S.max' hS + 1 - S.min' hS : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = _ := e
      _ ≤ _ := by linarith

/-- A tent function: `1` on `[a, b]`, `0` outside `(a − ε, b + ε)`. -/
def tentFun (a b ε : ℝ) (s : ℝ) : ℝ :=
  max 0 (min 1 (min ((s - (a - ε)) / ε) (((b + ε) - s) / ε)))

theorem continuous_tentFun (a b ε : ℝ) : Continuous (tentFun a b ε) := by
  unfold tentFun; fun_prop

theorem tentFun_nonneg (a b ε s : ℝ) : 0 ≤ tentFun a b ε s := le_max_left _ _

theorem tentFun_le_one (a b ε s : ℝ) : tentFun a b ε s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem tentFun_eq_one {a b ε s : ℝ} (hε : 0 < ε) (ha : a ≤ s) (hb : s ≤ b) :
    tentFun a b ε s = 1 := by
  unfold tentFun
  have h1 : 1 ≤ (s - (a - ε)) / ε := by rw [le_div_iff₀ hε]; linarith
  have h2 : 1 ≤ ((b + ε) - s) / ε := by rw [le_div_iff₀ hε]; linarith
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

theorem tentFun_eq_zero {a b ε s : ℝ} (hε : 0 < ε) (h : s ≤ a - ε ∨ b + ε ≤ s) :
    tentFun a b ε s = 0 := by
  unfold tentFun
  refine max_eq_left ?_
  refine (min_le_right _ _).trans ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-- A bounded continuous function of height alone. -/
def heightTest (g : ℝ → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ s, ‖g s‖ ≤ C) :
    ModelPt →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => g ω.1) (hg.comp continuous_fst) C
    (fun ω => hC _)

/-- Interval bound for the height law. -/
theorem IsModelLimit.measure_Icc_le {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) {a b : ℝ} (hab : a ≤ b) :
    ξ (Prod.fst ⁻¹' Set.Icc a b) ≤ ENNReal.ofReal (b - a) := by
  haveI := h.1
  have hE : MeasurableSet (Prod.fst ⁻¹' Set.Icc a b : Set ModelPt) :=
    measurable_fst measurableSet_Icc
  have hbound : ∀ ε > 0, ξ.real (Prod.fst ⁻¹' Set.Icc a b) ≤ b - a + 2 * ε := by
    intro ε hε
    set T := heightTest (tentFun a b ε) (continuous_tentFun a b ε) 1 (fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tentFun_nonneg _ _ _ _)]
      exact tentFun_le_one _ _ _ _) with hT
    have hlim := IsPointLimit.tendsto_real h T
    have hup : ∀ j, ((Finset.Icc 1 (N j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), T (modelPoint N u t j n) ≤
          b - a + 2 * ε + 1 / (N j : ℝ) := by
      intro j
      have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
      have hcard : ((Finset.Icc 1 (N j)).card : ℝ) = N j := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [hcard]
      have hsum : ∑ n ∈ Finset.Icc 1 (N j), T (modelPoint N u t j n) ≤
          (((Finset.Icc 1 (N j)).filter fun n : ℕ =>
            a - ε < (n : ℝ) / N j ∧ (n : ℝ) / N j < b + ε).card : ℝ) := by
        rw [← Finset.sum_boole]
        refine Finset.sum_le_sum fun n _ => ?_
        show tentFun a b ε ((n : ℝ) / N j) ≤ _
        split_ifs with hin
        · exact tentFun_le_one _ _ _ _
        · rw [tentFun_eq_zero hε]
          by_contra hcon
          push_neg at hcon
          exact hin ⟨hcon.1, hcon.2⟩
      have hcnt := card_filter_Icc_div_le (N j) (hN1 j) (α := a - ε) (β := b + ε)
        (by linarith)
      calc ((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), T (modelPoint N u t j n)
          ≤ ((N j : ℝ))⁻¹ * (N j * (b + ε - (a - ε)) + 1) := by
            gcongr
            exact hsum.trans hcnt
        _ = b - a + 2 * ε + 1 / (N j : ℝ) := by field_simp; ring
    have hlim2 : Tendsto (fun j => b - a + 2 * ε + 1 / (N j : ℝ)) atTop (𝓝 (b - a + 2 * ε)) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat.comp hN).const_add (b - a + 2 * ε)
      simpa using this
    have hint : ∫ ω, T ω ∂ξ ≤ b - a + 2 * ε :=
      le_of_tendsto_of_tendsto hlim hlim2 (Eventually.of_forall hup)
    rw [← integral_indicator_one hE]
    refine le_trans (integral_mono ((integrable_const (1 : ℝ)).indicator hE) (T.integrable ξ)
      fun ω => ?_) hint
    by_cases hω : ω ∈ (Prod.fst ⁻¹' Set.Icc a b : Set ModelPt)
    · rw [Set.indicator_of_mem hω]
      show (1 : ℝ) ≤ tentFun a b ε ω.1
      rw [tentFun_eq_one hε hω.1 hω.2]
    · rw [Set.indicator_of_notMem hω]
      exact tentFun_nonneg _ _ _ _
  have hle : ξ.real (Prod.fst ⁻¹' Set.Icc a b) ≤ b - a := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hbound (ε / 2) (by positivity)
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top ξ _)]
  exact ENNReal.ofReal_le_ofReal hle

/-- The height is uniform on `[0, 1]` ("Height is uniform on `[0, c]`"). -/
theorem IsModelLimit.map_height {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) :
    ξ.map Prod.fst = (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
  haveI := h.1
  have hF : IsClosed (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1 : Set ModelPt) :=
    isClosed_Icc.preimage continuous_fst
  have h01 : ξ (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) = 1 := by
    refine IsPointLimit.measure_closed_eq_one h hN1 hF fun j n hn => ?_
    have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
    refine ⟨show (0 : ℝ) ≤ (n : ℝ) / N j by positivity, ?_⟩
    show (n : ℝ) / N j ≤ 1
    rw [div_le_one hNpos]
    exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hc : ξ (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    (prob_compl_eq_zero_iff hF.measurableSet).mpr h01
  refine Measure.ext_of_Iic _ _ fun c => ?_
  rw [Measure.map_apply measurable_fst measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge c 0 with hc0 | hc0
  · have e : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun s hs => by
        have h1 : s ≤ c := hs.1
        have h2 : 0 ≤ s := hs.2.1
        linarith
    rw [e, measure_empty]
    refine le_antisymm (le_trans (measure_mono fun ω (hω : ω.1 ≤ c) => ?_) hc.le) bot_le
    intro hω'
    have h0 : 0 ≤ ω.1 := hω'.1
    linarith
  rcases le_or_gt c 1 with hc1 | hc1
  · have e : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hc1⟩
    rw [e, Real.volume_Icc, sub_zero]
    refine le_antisymm ?_ ?_
    · have hsub : (Prod.fst ⁻¹' Set.Iic c : Set ModelPt) ⊆
          Prod.fst ⁻¹' Set.Icc 0 c ∪ (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1)ᶜ := by
        intro ω (hω : ω.1 ≤ c)
        by_cases h0 : 0 ≤ ω.1
        · exact Or.inl ⟨h0, hω⟩
        · exact Or.inr fun h' => h0 h'.1
      calc ξ (Prod.fst ⁻¹' Set.Iic c) ≤ ξ (Prod.fst ⁻¹' Set.Icc 0 c) +
            ξ (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1)ᶜ := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (c - 0) + 0 := add_le_add (h.measure_Icc_le hN hN1 hc0) hc.le
        _ = ENNReal.ofReal c := by rw [sub_zero, add_zero]
    · have hsub : (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1 : Set ModelPt) ⊆
          Prod.fst ⁻¹' Set.Iic c ∪ Prod.fst ⁻¹' Set.Icc c 1 := by
        intro ω hω
        by_cases hle : ω.1 ≤ c
        · exact Or.inl hle
        · exact Or.inr ⟨(not_le.mp hle).le, hω.2⟩
      have h2 : (1 : ENNReal) ≤ ξ (Prod.fst ⁻¹' Set.Iic c) + ENNReal.ofReal (1 - c) := by
        rw [← h01]
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (h.measure_Icc_le hN hN1 hc1)))
      have e2 : ENNReal.ofReal c = 1 - ENNReal.ofReal (1 - c) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - c)]
        congr 1; ring
      rw [e2]
      exact tsub_le_iff_right.mpr h2
  · have e : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · rintro ⟨h1, h2⟩; exact ⟨h2.trans hc1.le, h1, h2⟩
    rw [e, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    refine le_antisymm prob_le_one ?_
    rw [← h01]
    exact measure_mono fun ω hω => hω.2.trans hc1.le

theorem IsModelLimit.ae_height_pos {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) : ∀ᵐ ω ∂ξ, 0 < ω.1 := by
  have hmap := h.map_height hN hN1
  have h0 : ξ (Prod.fst ⁻¹' Set.Iic (0 : ℝ)) = 0 := by
    rw [← Measure.map_apply measurable_fst measurableSet_Iic, hmap,
      Measure.restrict_apply measurableSet_Iic]
    have e : Set.Iic (0 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 0 := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [e, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
  rw [ae_iff]
  refine measure_mono_null (fun ω (hω : ¬ 0 < ω.1) => ?_) h0
  exact not_lt.mp hω

/-! ### The phase coordinate -/

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

/-- `|log(n+1) − log n − 1/n| ≤ 1/n²`. -/
theorem abs_log_succ_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.log ((n + 1 : ℕ) : ℝ) - Real.log n - 1 / n| ≤ 1 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n = Real.log (((n : ℝ) + 1) / n) := by
    rw [Real.log_div (by positivity) hn0.ne']; push_cast; ring
  rw [e]
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / n := by positivity
  have hup := Real.log_le_sub_one_of_pos hpos
  have hlo := Real.one_sub_inv_le_log_of_pos hpos
  have e1 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  have e2 : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
    rw [inv_div]; field_simp; ring
  rw [e1] at hup
  rw [e2] at hlo
  rw [abs_le]
  constructor
  · have : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) ^ 2 := by
      rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
  · have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    linarith

/-- The relation `SZ = exp(iτ/x) Z` on the coordinates, almost surely where `x > 0`
(equation (d:phase-coordinate)). -/
theorem IsModelLimit.phase {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {τ : ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) (ht : Tendsto (fun j => t j / N j) atTop (𝓝 τ)) :
    ∀ᵐ ω ∂ξ, 0 < ω.1 → ω.2.2.2.2 (0, 1) =
      Complex.exp (((τ / ω.1 : ℝ) : ℂ) * Complex.I) * ω.2.2.2.2 (0, 0) := by
  haveI := h.1
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂ξ, 1 / ((k : ℝ) + 1) ≤ ω.1 → ω.2.2.2.2 (0, 1) =
      Complex.exp (((τ / ω.1 : ℝ) : ℂ) * Complex.I) * ω.2.2.2.2 (0, 0) := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδdef
    have hδ : 0 < δ := by positivity
    have hδ2 : 0 < δ / 2 := by positivity
    -- the cutoff `0` below `δ/2`, `1` above `δ`
    set cut : ℝ → ℝ := fun s => max 0 (min 1 (2 * s / δ - 1)) with hcut
    have hcut_cont : Continuous cut := by rw [hcut]; fun_prop
    have hcut0 : ∀ s, 0 ≤ cut s := fun s => le_max_left _ _
    have hcut1 : ∀ s, cut s ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
    have hcut_low : ∀ s, s ≤ δ / 2 → cut s = 0 := by
      intro s hs
      refine max_eq_left ((min_le_right _ _).trans ?_)
      have : 2 * s / δ ≤ 1 := by rw [div_le_one hδ]; linarith
      linarith
    have hcut_high : ∀ s, δ ≤ s → cut s = 1 := by
      intro s hs
      have : 1 ≤ 2 * s / δ - 1 := by
        have : 2 ≤ 2 * s / δ := by rw [le_div_iff₀ hδ]; linarith
        linarith
      rw [hcut]
      simp only
      rw [min_eq_left this, max_eq_right zero_le_one]
    set ph : ℝ → ℂ := fun s => Complex.exp (((τ / max s (δ / 2) : ℝ) : ℂ) * Complex.I) with hph
    have hph_cont : Continuous ph := by
      rw [hph]
      refine Complex.continuous_exp.comp (Continuous.mul (Complex.continuous_ofReal.comp ?_)
        continuous_const)
      exact continuous_const.div (continuous_id.max continuous_const)
        fun s => (lt_of_lt_of_le hδ2 (le_max_right _ _)).ne'
    set F : ModelPt → ℝ := fun ω => min 1 (cut ω.1 *
      ‖ω.2.2.2.2 (0, 1) - ph ω.1 * ω.2.2.2.2 (0, 0)‖) with hF
    have hF_cont : Continuous F := by
      rw [hF]
      refine continuous_const.min ((hcut_cont.comp continuous_fst).mul (Continuous.norm ?_))
      refine ((continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))).sub ((hph_cont.comp continuous_fst).mul
        ((continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))))
    have hF0 : ∀ ω, 0 ≤ F ω := fun ω =>
      le_min zero_le_one (mul_nonneg (hcut0 _) (norm_nonneg _))
    have hF1 : ∀ ω, F ω ≤ 1 := fun ω => min_le_left _ _
    set T : ModelPt →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup F hF_cont 1
      (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]; exact hF1 ω) with hT
    -- the uniform bound on samples
    set B : ℕ → ℝ := fun j => 4 / δ ^ 2 * |t j / N j| * (1 / (N j : ℝ)) +
      2 / δ * |t j / N j - τ| with hB
    have hBlim : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun j => |t j / N j|) atTop (𝓝 |τ|) := ht.abs
      have h2 : Tendsto (fun j => 1 / (N j : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp hN
      have h3 : Tendsto (fun j => |t j / N j - τ|) atTop (𝓝 0) := by
        have := (ht.sub_const τ).abs
        simpa using this
      have := ((h1.const_mul (4 / δ ^ 2)).mul h2).add (h3.const_mul (2 / δ))
      simpa [hB] using this
    have hsample : ∀ j, ∀ n ∈ Finset.Icc 1 (N j), F (modelPoint N u t j n) ≤ B j := by
      intro j n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hB0 : 0 ≤ B j := by rw [hB]; positivity
      by_cases hlow : (n : ℝ) / N j ≤ δ / 2
      · show min 1 (cut ((n : ℝ) / N j) * _) ≤ B j
        rw [hcut_low _ hlow, zero_mul, min_eq_right zero_le_one]
        exact hB0
      push_neg at hlow
      refine (min_le_right _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (hcut1 _)).trans ?_
      have hmax : max ((n : ℝ) / N j) (δ / 2) = (n : ℝ) / N j := max_eq_left hlow.le
      have hz1 : (modelPoint N u t j n).2.2.2.2 (0, 1) = zArr (t j) (n + 1) := by
        show affArr (zArr (t j)) n (0, 1) = _
        have := affArr_zero_nat (zArr (t j)) hn1 1
        simpa using this
      have hz0 : (modelPoint N u t j n).2.2.2.2 (0, 0) = zArr (t j) n := by
        show affArr (zArr (t j)) n (0, 0) = _
        have := affArr_zero_nat (zArr (t j)) hn1 0
        simpa using this
      show ‖(modelPoint N u t j n).2.2.2.2 (0, 1) -
          ph ((n : ℝ) / N j) * (modelPoint N u t j n).2.2.2.2 (0, 0)‖ ≤ B j
      rw [hz1, hz0, hph]
      simp only
      rw [hmax, zArr, zArr, ← Complex.exp_add]
      have e : ((τ / ((n : ℝ) / N j) : ℝ) : ℂ) * Complex.I +
          ((t j * Real.log n : ℝ) : ℂ) * Complex.I =
          ((τ / ((n : ℝ) / N j) + t j * Real.log n : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e]
      refine (norm_exp_sub_exp_le _ _).trans ?_
      -- elementary estimate
      have hlog := abs_log_succ_sub_le hn1
      have key : t j * Real.log ((n + 1 : ℕ) : ℝ) - (τ / ((n : ℝ) / N j) + t j * Real.log n) =
          t j * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n - 1 / n) +
          (N j : ℝ) / n * (t j / N j - τ) := by
        field_simp
        ring
      rw [key]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N j : ℝ) / n)]
      have hnN : δ / 2 * N j < n := by rwa [lt_div_iff₀ hNpos] at hlow
      have hNn : (N j : ℝ) / n ≤ 2 / δ := by
        rw [div_le_div_iff₀ hn0 hδ]; linarith
      have hsq : 1 / (n : ℝ) ^ 2 ≤ 4 / δ ^ 2 * (1 / (N j : ℝ)) * (1 / N j) := by
        have hpos : 0 < δ / 2 * N j := by positivity
        have : (δ / 2 * N j) ^ 2 ≤ (n : ℝ) ^ 2 := by
          exact pow_le_pow_left₀ hpos.le hnN.le 2
        calc 1 / (n : ℝ) ^ 2 ≤ 1 / (δ / 2 * N j) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) this
          _ = 4 / δ ^ 2 * (1 / (N j : ℝ)) * (1 / N j) := by field_simp; ring
      have ht' : |t j| = |t j / N j| * N j := by
        rw [abs_div, Nat.abs_cast]; field_simp
      calc |t j| * |Real.log ((n + 1 : ℕ) : ℝ) - Real.log n - 1 / n| +
            (N j : ℝ) / n * |t j / N j - τ|
          ≤ |t j| * (4 / δ ^ 2 * (1 / (N j : ℝ)) * (1 / N j)) + 2 / δ * |t j / N j - τ| := by
            gcongr
            exact hlog.trans hsq
        _ = B j := by
            rw [hB, ht']
            simp only
            field_simp
    have hav : ∀ j, ((Finset.Icc 1 (N j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), T (modelPoint N u t j n) ≤ B j := by
      intro j
      have hcard : ((Finset.Icc 1 (N j)).card : ℝ) = N j := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
      rw [hcard]
      have hs : ∑ n ∈ Finset.Icc 1 (N j), T (modelPoint N u t j n) ≤ N j * B j := by
        have := Finset.sum_le_sum fun n hn => hsample j n hn
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at this
        exact this
      calc ((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), T (modelPoint N u t j n)
          ≤ ((N j : ℝ))⁻¹ * (N j * B j) := by gcongr
        _ = B j := by field_simp
    have hint0 : ∫ ω, T ω ∂ξ ≤ 0 :=
      le_of_tendsto_of_tendsto (IsPointLimit.tendsto_real h T) hBlim (Eventually.of_forall hav)
    have hint : ∫ ω, F ω ∂ξ = 0 :=
      le_antisymm hint0 (integral_nonneg hF0)
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => hF0 ω) (T.integrable ξ)).mp hint
    filter_upwards [hae] with ω hω hδω
    have hF : F ω = 0 := hω
    rw [hF] at hF
    have hcutω : cut ω.1 = 1 := hcut_high _ hδω
    have hmaxω : max ω.1 (δ / 2) = ω.1 := max_eq_left (by linarith)
    have h0 : min 1 (cut ω.1 * ‖ω.2.2.2.2 (0, 1) - ph ω.1 * ω.2.2.2.2 (0, 0)‖) = 0 := hω
    rw [hcutω, one_mul] at h0
    have hnorm : ‖ω.2.2.2.2 (0, 1) - ph ω.1 * ω.2.2.2.2 (0, 0)‖ = 0 := by
      rcases min_choice 1 ‖ω.2.2.2.2 (0, 1) - ph ω.1 * ω.2.2.2.2 (0, 0)‖ with hm | hm
      · rw [hm] at h0; exact absurd h0 one_ne_zero
      · rw [hm] at h0; exact h0
    have := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    rw [this, hph]
    simp only
    rw [hmaxω]
  rw [← ae_all_iff] at hk
  filter_upwards [hk] with ω hω hpos
  obtain ⟨k, hkω⟩ := exists_nat_one_div_lt hpos
  exact hω k hkω.le

/-! ### The coordinates `A`, `Z` and the model -/

/-- `z` if `|z| = 1`, else `1`. -/
def unitPart (z : ℂ) : ℂ := if ‖z‖ = 1 then z else 1

/-- `z` if `|z| ≤ 1`, else `0`. -/
def ballPart (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else 0

theorem norm_unitPart (z : ℂ) : ‖unitPart z‖ = 1 := by
  unfold unitPart; split_ifs with h
  · exact h
  · exact norm_one

theorem norm_ballPart_le (z : ℂ) : ‖ballPart z‖ ≤ 1 := by
  unfold ballPart; split_ifs with h
  · exact h
  · simp

theorem measurable_unitPart : Measurable unitPart :=
  Measurable.ite (measurableSet_eq_fun continuous_norm.measurable measurable_const)
    measurable_id measurable_const

theorem measurable_ballPart : Measurable ballPart :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id measurable_const

theorem unitPart_of {z : ℂ} (h : ‖z‖ = 1) : unitPart z = z := if_pos h

theorem ballPart_of {z : ℂ} (h : ‖z‖ ≤ 1) : ballPart z = z := if_pos h

/-- The height coordinate `x`. -/
def modelX (ω : ModelPt) : ℝ := ω.1

/-- The coordinate `A` of `a_j(n)`. -/
def modelA (ω : ModelPt) : ℂ := ballPart (ω.2.2.1 (0, 0))

/-- The coordinate `Z` of `z_j(n) = n^{it_j}`. -/
def modelZ (ω : ModelPt) : ℂ := unitPart (ω.2.2.2.2 (0, 0))

/-- Points where the `a`- and `z`-coordinates at nonnegative offsets are in the unit disc and on
the unit circle. -/
def modelGood : Set ModelPt := {ω | ∀ r : ℕ, ‖ω.2.2.2.2 (0, (r : ℤ))‖ = 1 ∧ ‖ω.2.2.1 (0, (r : ℤ))‖ ≤ 1}

theorem isClosed_modelGood : IsClosed modelGood := by
  have : modelGood = ⋂ r : ℕ, ({ω : ModelPt | ‖ω.2.2.2.2 (0, (r : ℤ))‖ = 1} ∩
      {ω : ModelPt | ‖ω.2.2.1 (0, (r : ℤ))‖ ≤ 1}) := by
    ext ω; simp [modelGood]
  rw [this]
  refine isClosed_iInter fun r => IsClosed.inter (isClosed_eq ?_ continuous_const)
    (isClosed_le ?_ continuous_const)
  · exact ((continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).norm
  · exact ((continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp
      continuous_snd))).norm

theorem IsModelLimit.ae_good {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {ξ : Measure ModelPt}
    (h : IsModelLimit N u t ξ) (hN1 : ∀ j, 1 ≤ N j) (hb : ∀ j n, ‖u j n‖ ≤ 1) :
    ∀ᵐ ω ∂ξ, ω ∈ modelGood := by
  refine IsPointLimit.ae_mem h hN1 isClosed_modelGood fun j n hn r => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  refine ⟨?_, ?_⟩
  · show ‖affArr (zArr (t j)) n (0, (r : ℤ))‖ = 1
    rw [affArr_zero_nat _ hn1, norm_zArr]
  · show ‖affArr (aArr (u j) (t j)) n (0, (r : ℤ))‖ ≤ 1
    rw [affArr_zero_nat _ hn1]
    exact norm_aArr_le (hb j) _ _

/-- The common model at height one is a twist model. -/
theorem IsModelLimit.isTwistModel {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {τ : ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) (hb : ∀ j n, ‖u j n‖ ≤ 1)
    (ht : Tendsto (fun j => t j / N j) atTop (𝓝 τ)) :
    IsTwistModel ξ modelShift modelX modelA modelZ τ where
  prob := h.1
  mp := h.measurePreserving hN hN1 hb
  meas_x := measurable_fst
  x_inv := fun _ => rfl
  x_pos := h.ae_height_pos hN hN1
  x_ac := by
    have : ξ.map modelX = (volume : Measure ℝ).restrict (Set.Icc 0 1) := h.map_height hN hN1
    rw [this]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  meas_A := measurable_ballPart.comp ((continuous_apply _).comp (continuous_fst.comp
    (continuous_snd.comp continuous_snd))).measurable
  norm_A := fun ω => norm_ballPart_le _
  meas_Z := measurable_unitPart.comp ((continuous_apply _).comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))).measurable
  norm_Z := fun ω => norm_unitPart _
  twist := by
    filter_upwards [h.ae_good hN1 hb, h.phase hN hN1 ht, h.ae_height_pos hN hN1] with ω hg hph hx
    have h1 : (modelShift ω).2.2.2.2 (0, 0) = ω.2.2.2.2 (0, 1) := by
      show ω.2.2.2.2 (0, 0 + (((0 : ℕ) : ℤ) + 1)) = _
      norm_num
    show unitPart ((modelShift ω).2.2.2.2 (0, 0)) = _ * unitPart (ω.2.2.2.2 (0, 0))
    rw [h1, unitPart_of (by simpa using (hg 1).1), unitPart_of (by simpa using (hg 0).1)]
    exact hph hx

/-! ### Identification of the original coordinate -/

/-- The autocorrelations of `ZA` in the common model are those of the weight limit:
`ZA` is the coordinate of `u_j(n) = z_j(n) a_j(n)` ("The original coordinate is `ZA`"). -/
theorem IsModelLimit.integral_corr {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} {η : Measure Seq2} (h : IsModelLimit N u t ξ)
    (hη : IsWeightLimit (fun _ => 1) N u η) (hN1 : ∀ j, 1 ≤ N j)
    (hb : ∀ j n, ‖u j n‖ ≤ 1) (n : ℕ) :
    ∫ y, conj (y 0) * y n ∂η =
      ∫ ω, conj (modelZ ω * modelA ω) *
        (modelZ (modelShift^[n] ω) * modelA (modelShift^[n] ω)) ∂ξ := by
  haveI := h.1
  haveI := hη.1
  -- the model side
  set G : ModelPt →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => conj (clampC 1 (ω.2.2.2.2 (0, 0)) * clampC 1 (ω.2.2.1 (0, 0))) *
      (clampC 1 (ω.2.2.2.2 (0, (n : ℤ))) * clampC 1 (ω.2.2.1 (0, (n : ℤ)))))
    (by
      have hz : ∀ i : AffIdx, Continuous fun ω : ModelPt => clampC 1 (ω.2.2.2.2 i) := fun i =>
        (continuous_clampC 1).comp ((continuous_apply i).comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      have ha : ∀ i : AffIdx, Continuous fun ω : ModelPt => clampC 1 (ω.2.2.1 i) := fun i =>
        (continuous_clampC 1).comp ((continuous_apply i).comp (continuous_fst.comp
          (continuous_snd.comp continuous_snd)))
      exact (Complex.continuous_conj.comp ((hz _).mul (ha _))).mul ((hz _).mul (ha _)))
    (2 * 1 * (2 * 1) * (2 * 1 * (2 * 1))) (fun ω => by
      rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul]
      have h1 := norm_clampC_le zero_le_one (ω.2.2.2.2 (0, 0))
      have h2 := norm_clampC_le zero_le_one (ω.2.2.1 (0, 0))
      have h3 := norm_clampC_le zero_le_one (ω.2.2.2.2 (0, (n : ℤ)))
      have h4 := norm_clampC_le zero_le_one (ω.2.2.1 (0, (n : ℤ)))
      gcongr) with hG
  have hmodel : ∫ ω, conj (modelZ ω * modelA ω) *
      (modelZ (modelShift^[n] ω) * modelA (modelShift^[n] ω)) ∂ξ = ∫ ω, G ω ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [h.ae_good hN1 hb] with ω hg
    have hz0 := (hg 0).1
    have ha0 := (hg 0).2
    have hzn := (hg n).1
    have han := (hg n).2
    simp only [Nat.cast_zero] at hz0 ha0
    have e1 : modelZ (modelShift^[n] ω) = ω.2.2.2.2 (0, (n : ℤ)) := by
      rw [modelZ, modelShift_iterate_z, affShift_iterate_apply]
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact unitPart_of hzn
    have e2 : modelA (modelShift^[n] ω) = ω.2.2.1 (0, (n : ℤ)) := by
      rw [modelA, modelShift_iterate_a, affShift_iterate_apply]
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact ballPart_of han
    rw [e1, e2, modelZ, modelA, unitPart_of hz0, ballPart_of ha0]
    show _ = conj (clampC 1 (ω.2.2.2.2 (0, 0)) * clampC 1 (ω.2.2.1 (0, 0))) *
      (clampC 1 (ω.2.2.2.2 (0, (n : ℤ))) * clampC 1 (ω.2.2.1 (0, (n : ℤ))))
    rw [clampC_of_norm_le hz0.le, clampC_of_norm_le ha0, clampC_of_norm_le hzn.le,
      clampC_of_norm_le han]
  -- the weight side
  have hball : ∀ᵐ y ∂η, y ∈ weightBall 1 := by
    have hne : ∀ᶠ j in atTop, (Finset.Icc ((fun _ => 1) j) (N j)).Nonempty :=
      Eventually.of_forall fun j => Finset.nonempty_Icc.mpr (hN1 j)
    have h1 := hη.measure_closed_eq_one hne (isClosed_weightBall 1) fun j n =>
      weightPoint_mem_weightBall zero_le_one (hb j) n
    rw [ae_iff]
    have := prob_compl_eq_one_sub (μ := η) (isClosed_weightBall 1).measurableSet
    rw [h1, tsub_self] at this
    exact this
  have hweight : ∫ y, conj (y 0) * y n ∂η = ∫ y, corrTest 1 zero_le_one n y ∂η :=
    integral_congr_ae (hball.mono fun y hy => (corrTest_apply_of_mem zero_le_one n hy).symm)
  rw [hmodel, hweight]
  refine tendsto_nhds_unique (hη.2 (corrTest 1 zero_le_one n)) ?_
  refine (h.2 G).congr fun j => ?_
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [corrTest_apply_of_mem zero_le_one n (weightPoint_mem_weightBall zero_le_one (hb j) m)]
  have hw0 : weightPoint (u j) m 0 = u j m := coord0_weightPoint (u j) hm1
  have hwn : weightPoint (u j) m (n : ℤ) = u j (m + n) := by
    simp only [weightPoint, extendByZero]
    have hpos : (0 : ℤ) < (m : ℤ) + n := by omega
    rw [if_pos hpos]
    rfl
  rw [hw0, hwn]
  show conj (clampC 1 (affArr (zArr (t j)) m (0, 0)) *
      clampC 1 (affArr (aArr (u j) (t j)) m (0, 0))) *
    (clampC 1 (affArr (zArr (t j)) m (0, (n : ℤ))) *
      clampC 1 (affArr (aArr (u j) (t j)) m (0, (n : ℤ)))) = _
  have z0 := affArr_zero_nat (zArr (t j)) hm1 0
  have a0 := affArr_zero_nat (aArr (u j) (t j)) hm1 0
  have zn := affArr_zero_nat (zArr (t j)) hm1 n
  have an := affArr_zero_nat (aArr (u j) (t j)) hm1 n
  simp only [Nat.cast_zero, add_zero] at z0 a0
  rw [z0, a0, zn, an, clampC_of_norm_le (norm_zArr _ _).le,
    clampC_of_norm_le (norm_aArr_le (hb j) _ _), clampC_of_norm_le (norm_zArr _ _).le,
    clampC_of_norm_le (norm_aArr_le (hb j) _ _), zArr_mul_aArr, zArr_mul_aArr]

end
end GelfondSarnak.Morphic
