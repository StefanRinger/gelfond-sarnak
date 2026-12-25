import GelfondSarnak.SpectralGap.GapKomlos
import GelfondSarnak.SpectralGap.GapPos
import GelfondSarnak.SpectralGap.GapMulti
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits of positive Taylor kernels

Paper: e:gram. A Taylor kernel family is a family of `d × d` matrix fields indexed by pairs of
multi-indices, together with weighted trace coordinates `δ_ρ = Σ_b ρ^{|b|} tr k_{bb}`. Positivity,
the trace identities and the expansion identities along leaves are convex conditions, so they
survive forward convex combinations. At a point where all coordinates converge, the weighted
traces dominate the kernel entries, and the expansion identity passes to the limit by dominated
convergence. No Fubini argument is needed: the identity holds at every displacement.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology
open scoped BigOperators ComplexConjugate ComplexOrder

variable {Ω : Type*} {d : ℕ} {κ : Type} [Fintype κ]

/-- The vector space of Taylor kernel families. -/
abbrev GapV (Ω : Type*) (d : ℕ) (κ : Type) :=
  ((κ → ℕ) → (κ → ℕ) → Ω → Matrix (Fin d) (Fin d) ℂ) × (ℕ → Ω → ℝ)

/-- The index type of the real coordinates. -/
abbrev GapCoordIdx (d : ℕ) (κ : Type) := ((κ → ℕ) × (κ → ℕ) × Fin d × Fin d × Bool) ⊕ ℕ

/-- The real coordinates of a kernel family. -/
def gapCoord : GapCoordIdx d κ → GapV Ω d κ →ₗ[ℝ] (Ω → ℝ)
  | Sum.inl (b, b', i, j, true) =>
      { toFun := fun v z => (v.1 b b' z i j).re
        map_add' := fun v w => by funext z; simp
        map_smul' := fun c v => by funext z; simp }
  | Sum.inl (b, b', i, j, false) =>
      { toFun := fun v z => (v.1 b b' z i j).im
        map_add' := fun v w => by funext z; simp
        map_smul' := fun c v => by funext z; simp }
  | Sum.inr ρ =>
      { toFun := fun v z => v.2 ρ z
        map_add' := fun v w => by funext z; simp
        map_smul' := fun c v => by funext z; simp }

/-- The kernel of a family at a point. -/
def gapKz (v : GapV Ω d κ) (z : Ω) : ((κ → ℕ) × Fin d) → ((κ → ℕ) × Fin d) → ℂ :=
  fun p q => v.1 p.1 q.1 z p.2 q.2

/-- Positivity at every point. -/
def gapSetPSD : Set (GapV Ω d κ) := {v | ∀ z, GapPSD (gapKz v z)}

/-- Weighted trace coordinates. -/
def gapSetDelta : Set (GapV Ω d κ) :=
  {v | ∀ (ρ : ℕ) z, HasSum (fun b => (ρ : ℝ) ^ gapDeg b * (Matrix.trace (v.1 b b z)).re) (v.2 ρ z)}

/-- Expansion identities along a family of displacements. -/
def gapSetId {Y : Type*} (pt : Ω → Y → Ω) (wt : Y → (κ → ℕ) × (κ → ℕ) → ℂ) :
    Set (GapV Ω d κ) :=
  {v | ∀ z (y : Y) (i j : Fin d),
    HasSum (fun p => wt y p * v.1 p.1 p.2 z i j) (v.1 0 0 (pt z y) i j)}

theorem gapPSD_add_smul {ι : Type*} {k k' : ι → ι → ℂ} (h : GapPSD k) (h' : GapPSD k') {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : GapPSD (fun p q => (s : ℂ) * k p q + (t : ℂ) * k' p q) :=
  (h.smul hs).add (h'.smul ht)

theorem gapSetPSD_convex : Convex ℝ (gapSetPSD (Ω := Ω) (d := d) (κ := κ)) := by
  intro v hv w hw s t hs ht _ z
  have := gapPSD_add_smul (hv z) (hw z) hs ht
  convert this using 1
  funext p q
  simp [gapKz, Complex.real_smul]

theorem gapSetDelta_convex : Convex ℝ (gapSetDelta (Ω := Ω) (d := d) (κ := κ)) := by
  intro v hv w hw s t hs ht _ ρ z
  have := ((hv ρ z).mul_left s).add ((hw ρ z).mul_left t)
  convert this using 1
  · funext b
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    ring

theorem gapSetId_convex {Y : Type*} (pt : Ω → Y → Ω) (wt : Y → (κ → ℕ) × (κ → ℕ) → ℂ) :
    Convex ℝ (gapSetId (d := d) pt wt) := by
  intro v hv w hw s t hs ht _ z y i j
  have := ((hv z y i j).mul_left (s : ℂ)).add ((hw z y i j).mul_left (t : ℂ))
  convert this using 1
  · funext p
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul]
    ring
  · simp [Complex.real_smul]

theorem gap_tendsto_complex {f : ℕ → ℂ} {a b : ℝ}
    (hre : Tendsto (fun m => (f m).re) atTop (𝓝 a))
    (him : Tendsto (fun m => (f m).im) atTop (𝓝 b)) :
    Tendsto f atTop (𝓝 ⟨a, b⟩) := by
  have h := ((Complex.continuous_ofReal.tendsto a).comp hre).add
    (((Complex.continuous_ofReal.tendsto b).comp him).mul_const Complex.I)
  have e : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [e]
  refine h.congr fun m => ?_
  simp [Complex.re_add_im]

/-- Convergence of all coordinates at a point. -/
def GapConv (G : ℕ → GapV Ω d κ) (z : Ω) : Prop :=
  ∀ k : GapCoordIdx d κ, ∃ l, Tendsto (fun m => gapCoord k (G m) z) atTop (𝓝 l)

/-- The limit kernel. -/
def gapLimC (G : ℕ → GapV Ω d κ) (b b' : κ → ℕ) (z : Ω) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => limUnder atTop fun m => (G m).1 b b' z i j

/-- The limit weighted traces. -/
def gapLimD (G : ℕ → GapV Ω d κ) (ρ : ℕ) (z : Ω) : ℝ := limUnder atTop fun m => (G m).2 ρ z

theorem gap_tendsto_limC {G : ℕ → GapV Ω d κ} {z : Ω} (hz : GapConv G z) (b b' : κ → ℕ)
    (i j : Fin d) :
    Tendsto (fun m => (G m).1 b b' z i j) atTop (𝓝 (gapLimC G b b' z i j)) := by
  obtain ⟨a, ha⟩ := hz (Sum.inl (b, b', i, j, true))
  obtain ⟨c, hc⟩ := hz (Sum.inl (b, b', i, j, false))
  exact tendsto_nhds_limUnder ⟨_, gap_tendsto_complex ha hc⟩

theorem gap_tendsto_limD {G : ℕ → GapV Ω d κ} {z : Ω} (hz : GapConv G z) (ρ : ℕ) :
    Tendsto (fun m => (G m).2 ρ z) atTop (𝓝 (gapLimD G ρ z)) := by
  obtain ⟨a, ha⟩ := hz (Sum.inr ρ)
  exact tendsto_nhds_limUnder ⟨_, ha⟩

theorem gap_limC_psd {G : ℕ → GapV Ω d κ} {z : Ω} (hz : GapConv G z)
    (hG : ∀ m, G m ∈ gapSetPSD) : GapPSD (fun p q : (κ → ℕ) × Fin d => gapLimC G p.1 q.1 z p.2 q.2) := by
  intro s c
  have ht : Tendsto (fun m => ∑ i ∈ s, ∑ j ∈ s, conj (c i) * (G m).1 i.1 j.1 z i.2 j.2 * c j)
      atTop (𝓝 (∑ i ∈ s, ∑ j ∈ s, conj (c i) * gapLimC G i.1 j.1 z i.2 j.2 * c j)) :=
    tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      ((gap_tendsto_limC hz _ _ _ _).const_mul _).mul_const _
  exact ge_of_tendsto' ht fun m => hG m z s c

theorem gap_trace_re_nonneg {k : (κ → ℕ) × Fin d → (κ → ℕ) × Fin d → ℂ} (hk : GapPSD k)
    (b : κ → ℕ) : 0 ≤ ∑ i : Fin d, (k (b, i) (b, i)).re :=
  Finset.sum_nonneg fun i _ => hk.diag_re_nonneg _

theorem gap_trace_re_eq (M : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace M).re = ∑ i, (M i i).re := by
  simp [Matrix.trace]

/-- The limit weighted traces dominate the limit kernel. -/
theorem gap_limC_delta {G : ℕ → GapV Ω d κ} {z : Ω} (hz : GapConv G z)
    (hP : ∀ m, G m ∈ gapSetPSD) (hD : ∀ m, G m ∈ gapSetDelta) (ρ : ℕ) (s : Finset (κ → ℕ)) :
    ∑ b ∈ s, (ρ : ℝ) ^ gapDeg b * (Matrix.trace (gapLimC G b b z)).re ≤ gapLimD G ρ z := by
  have ht : Tendsto (fun m => ∑ b ∈ s, (ρ : ℝ) ^ gapDeg b * (Matrix.trace ((G m).1 b b z)).re)
      atTop (𝓝 (∑ b ∈ s, (ρ : ℝ) ^ gapDeg b * (Matrix.trace (gapLimC G b b z)).re)) := by
    refine tendsto_finset_sum _ fun b _ => Tendsto.const_mul _ ?_
    simp only [gap_trace_re_eq]
    exact tendsto_finset_sum _ fun i _ =>
      (Complex.continuous_re.tendsto _).comp (gap_tendsto_limC hz b b i i)
  refine le_of_tendsto_of_tendsto ht (gap_tendsto_limD hz ρ) (Eventually.of_forall fun m => ?_)
  refine sum_le_hasSum s (fun b _ => ?_) (hD m ρ z)
  rw [gap_trace_re_eq]
  exact mul_nonneg (by positivity) (gap_trace_re_nonneg (hP m z) b)

/-- The trace bound for one family member. -/
theorem gap_trace_le {v : GapV Ω d κ} (hP : v ∈ gapSetPSD) (hD : v ∈ gapSetDelta) (ρ : ℕ)
    (hρ : 0 < ρ) (z : Ω) (b : κ → ℕ) :
    (Matrix.trace (v.1 b b z)).re ≤ v.2 ρ z / (ρ : ℝ) ^ gapDeg b := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_hasSum (hD ρ z) b fun b' _ => ?_
  rw [gap_trace_re_eq]
  exact mul_nonneg (by positivity) (gap_trace_re_nonneg (hP z) b')

/-- The entry bound for one family member. -/
theorem gap_entry_le {v : GapV Ω d κ} (hP : v ∈ gapSetPSD) (z : Ω) (b b' : κ → ℕ) (i j : Fin d) :
    ‖v.1 b b' z i j‖ ≤
      Real.sqrt ((Matrix.trace (v.1 b b z)).re * (Matrix.trace (v.1 b' b' z)).re) := by
  have h := (hP z).norm_le_sqrt (b, i) (b', j)
  rw [← Real.sqrt_mul ((hP z).diag_re_nonneg _)] at h
  refine h.trans (Real.sqrt_le_sqrt ?_)
  simp only [gapKz, gap_trace_re_eq]
  apply mul_le_mul
  · exact Finset.single_le_sum (f := fun i => ((v.1 b b z) i i).re)
      (fun k _ => (hP z).diag_re_nonneg (b, k)) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun i => ((v.1 b' b' z) i i).re)
      (fun k _ => (hP z).diag_re_nonneg (b', k)) (Finset.mem_univ j)
  · exact (hP z).diag_re_nonneg (b', j)
  · exact gap_trace_re_nonneg (hP z) b

/-- The entry bound in terms of the weighted trace coordinate. -/
theorem gap_entry_le_delta {v : GapV Ω d κ} (hP : v ∈ gapSetPSD) (hD : v ∈ gapSetDelta) (ρ : ℕ)
    (hρ : 0 < ρ) {D : ℝ} (z : Ω) (hvD : v.2 ρ z ≤ D) (b b' : κ → ℕ) (i j : Fin d) :
    ‖v.1 b b' z i j‖ ≤ D / (Real.sqrt ρ ^ gapDeg b * Real.sqrt ρ ^ gapDeg b') := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ'
  have h1 := gap_trace_le hP hD ρ hρ z b
  have h2 := gap_trace_le hP hD ρ hρ z b'
  have hD0 : 0 ≤ v.2 ρ z := le_trans (by
      rw [gap_trace_re_eq]; exact mul_nonneg (by positivity) (gap_trace_re_nonneg (hP z) 0))
    (le_hasSum (hD ρ z) 0 fun b'' _ => by
      rw [gap_trace_re_eq]; exact mul_nonneg (by positivity) (gap_trace_re_nonneg (hP z) b''))
  have hsq : ∀ n : ℕ, Real.sqrt (D / (ρ : ℝ) ^ n) = Real.sqrt D / Real.sqrt ρ ^ n := by
    intro n
    have e : ((ρ : ℝ)) ^ n = (Real.sqrt ρ ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ'.le]
    rw [Real.sqrt_div' _ (by positivity), e, Real.sqrt_sq (by positivity)]
  have hD' : 0 ≤ D := hD0.trans hvD
  calc ‖v.1 b b' z i j‖
      ≤ Real.sqrt ((Matrix.trace (v.1 b b z)).re * (Matrix.trace (v.1 b' b' z)).re) :=
        gap_entry_le hP z b b' i j
    _ ≤ Real.sqrt (D / (ρ : ℝ) ^ gapDeg b * (D / (ρ : ℝ) ^ gapDeg b')) := by
        apply Real.sqrt_le_sqrt
        have := gap_trace_re_nonneg (hP z) b; have := gap_trace_re_nonneg (hP z) b'
        rw [gap_trace_re_eq, gap_trace_re_eq] at *
        apply mul_le_mul (h1.trans (div_le_div_of_nonneg_right hvD (by positivity)))
          (h2.trans (div_le_div_of_nonneg_right hvD (by positivity))) (by assumption)
          (by positivity)
    _ = D / (Real.sqrt ρ ^ gapDeg b * Real.sqrt ρ ^ gapDeg b') := by
        rw [Real.sqrt_mul (by positivity), hsq, hsq]
        field_simp
        rw [Real.sq_sqrt hD']

/-- Paper: e:gram. The expansion identity passes to the limit kernel. -/
theorem gap_limC_id {Y : Type*} (pt : Ω → Y → Ω) (wt : Y → (κ → ℕ) × (κ → ℕ) → ℂ)
    (ζ : Y → κ → ℂ) (hwt : ∀ y p, ‖wt y p‖ ≤ ‖gapMono (ζ y) p.1‖ * ‖gapMono (ζ y) p.2‖)
    {G : ℕ → GapV Ω d κ} {z : Ω} (hz : GapConv G z) (hP : ∀ m, G m ∈ gapSetPSD)
    (hD : ∀ m, G m ∈ gapSetDelta) (hI : ∀ m, G m ∈ gapSetId pt wt) (y : Y) (i j : Fin d) :
    HasSum (fun p => wt y p * gapLimC G p.1 p.2 z i j) (gapLimC G 0 0 (pt z y) i j) := by
  set ρ : ℕ := ⌈4 * ∑ α, ‖ζ y α‖ ^ 2⌉₊ + 1 with hρdef
  have hρ : 0 < ρ := Nat.succ_pos _
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ'
  set x : κ → ℝ := fun α => ‖ζ y α‖ / Real.sqrt ρ with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => by positivity
  have hx1 : ∀ α, x α < 1 := by
    intro α
    rw [hx, div_lt_one hs, Real.lt_sqrt (norm_nonneg _)]
    have h1 : ‖ζ y α‖ ^ 2 ≤ ∑ α, ‖ζ y α‖ ^ 2 :=
      Finset.single_le_sum (f := fun α => ‖ζ y α‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ α)
    have h2 : 4 * ∑ α, ‖ζ y α‖ ^ 2 ≤ ⌈4 * ∑ α, ‖ζ y α‖ ^ 2⌉₊ := Nat.le_ceil _
    have h3 : (0 : ℝ) ≤ ∑ α, ‖ζ y α‖ ^ 2 := by positivity
    simp only [hρdef]; push_cast; nlinarith
  obtain ⟨D, hDb⟩ := (gap_tendsto_limD hz ρ).bddAbove_range
  have hDm : ∀ m, (G m).2 ρ z ≤ D := fun m => hDb ⟨m, rfl⟩
  have hmono : ∀ b : κ → ℕ, ‖gapMono (ζ y) b‖ / Real.sqrt ρ ^ gapDeg b = gapMono x b := by
    intro b
    rw [norm_gapMono, gapMono, gapMono, hx, gapDeg, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_div_distrib]
    simp [div_pow]
  set bound : (κ → ℕ) × (κ → ℕ) → ℝ := fun p => D * (gapMono x p.1 * gapMono x p.2)
  have hbound : Summable bound := by
    have h1 := gap_summable_mono x hx0 hx1
    have := Summable.mul_of_nonneg h1 h1 (fun b => gapMono_nonneg x hx0 b)
      (fun b => gapMono_nonneg x hx0 b)
    exact this.mul_left D
  have hle : ∀ m p, ‖wt y p * (G m).1 p.1 p.2 z i j‖ ≤ bound p := by
    intro m p
    rw [norm_mul]
    calc ‖wt y p‖ * ‖(G m).1 p.1 p.2 z i j‖
        ≤ (‖gapMono (ζ y) p.1‖ * ‖gapMono (ζ y) p.2‖) *
            (D / (Real.sqrt ρ ^ gapDeg p.1 * Real.sqrt ρ ^ gapDeg p.2)) :=
          mul_le_mul (hwt y p) (gap_entry_le_delta (hP m) (hD m) ρ hρ z (hDm m) _ _ _ _)
            (norm_nonneg _) (by positivity)
      _ = bound p := by
          simp only [bound, ← hmono]; field_simp
  have hlim : ∀ p, Tendsto (fun m => wt y p * (G m).1 p.1 p.2 z i j) atTop
      (𝓝 (wt y p * gapLimC G p.1 p.2 z i j)) := fun p =>
    (gap_tendsto_limC hz p.1 p.2 i j).const_mul _
  have hT := tendsto_tsum_of_dominated_convergence hbound hlim (Eventually.of_forall (hle ·))
  have hval : (fun m => ∑' p, wt y p * (G m).1 p.1 p.2 z i j) =
      fun m => (G m).1 0 0 (pt z y) i j := by
    funext m; exact (hI m z y i j).tsum_eq
  rw [hval] at hT
  have hsum : Summable fun p => wt y p * gapLimC G p.1 p.2 z i j := by
    refine Summable.of_norm_bounded hbound fun p => ?_
    exact le_of_tendsto ((hlim p).norm) (Eventually.of_forall fun m => hle m p)
  have hlimval : gapLimC G 0 0 (pt z y) i j = ∑' p, wt y p * gapLimC G p.1 p.2 z i j :=
    hT.limUnder_eq
  rw [hlimval]
  exact hsum.hasSum

end GelfondSarnak.Spectral
