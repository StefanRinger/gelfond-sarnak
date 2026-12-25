import GelfondSarnak.LocalLaws.MixedLargeSRoot
import GelfondSarnak.LocalLaws.MixedLargeInterfaces
import GelfondSarnak.PisotNumeration.COstLBand

/-!
# The upper frame of case Z

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`: "Use upper coordinates
`𝒫_{z,h}(v) = (vφ^{-h}, vφ^{-h-1})`, `𝒫_{a,h}(v) = (v/Q_a^h, 0)`. … Bands are formed separately
for the families, so the band matrices of one family are those of its numeration: Fibonacci
matrices for the Zeckendorf family and the diagonal matrices `Q_a^{h-h'}` in an ordinary
family." Table `cllt:upper-parameter-table`: heights in `[0, L_b]`, at most `4L_b/ε + 40` labels,
grid denominators `c_grid Q ≤ R ≤ 2Q^{10}`.

The frame `mixedsFrame` has the Zeckendorf labels `(i, k)` of `COst` (coordinates
`costlUpperV`, heights `ε(H+1+k)`, denominator `⌈Q^5⌉`) and the ordinary labels `(i, a, k)`
(window `u = H_a + 1 + k`, coordinate `(Q_a^{-u}, 0)`, height `u log_N Q_a`, denominator `Q_a`).

* `mixeds_band_mono`, `mixeds_band_const`, `mixeds_band_sum`: the band hypothesis is monotone in
  `C_A, L_b`, survives renaming a single family, and holds for disjoint unions of families;
* `mixeds_band_ord`: the band hypothesis of the ordinary families (`C_A = 1`, `C₀ = 0`);
* `mixeds_oq_facts`, `mixeds_oh_facts`: `Q/q < Q_a ≤ Q`, `N^c ≤ Q_a^{⌈c log_{Q_a} N⌉} ≤ Q_a N^c`;
* `mixedsConsts`: the constants of the case-Z shapes;
* `mixeds_frameOK`: the frame satisfies `MixedFrameOK`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## The band hypothesis: generic operations -/

theorem mixeds_band_mono {ι : Type} {ng nfam d : ℕ} {grp : ι → Fin ng} {fam : ι → Fin nfam}
    {ht : ι → ℝ} {v : ι → Fin d → ℝ} {N Q C₀ CA CA' Lb Lb' : ℝ}
    (h : CUpBandHypothesis grp fam ht v N Q C₀ CA Lb) (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (hCA : CA ≤ CA') (hLb : Lb ≤ Lb') : CUpBandHypothesis grp fam ht v N Q C₀ CA' Lb' := by
  refine ⟨fun b => ⟨(h.1 b).1, (h.1 b).2.trans hLb⟩, fun γ hγ i φ a => ?_⟩
  intro band hex
  obtain ⟨b₀, hb₀, hall⟩ := h.2 γ hγ i φ a hex
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  obtain ⟨M, hM, hv⟩ := hall b hb
  refine ⟨M, fun m n => (hM m n).trans ?_, hv⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hQ _))
    (Real.rpow_nonneg hN _)

theorem mixeds_band_const {ι : Type} {ng nfam d : ℕ} {grp : ι → Fin ng} {ht : ι → ℝ}
    {v : ι → Fin d → ℝ} {N Q C₀ CA Lb : ℝ}
    (h : CUpBandHypothesis grp (fun _ => (0 : Fin 1)) ht v N Q C₀ CA Lb) (φ₀ : Fin nfam) :
    CUpBandHypothesis grp (fun _ => φ₀) ht v N Q C₀ CA Lb := by
  refine ⟨h.1, fun γ hγ i φ a => ?_⟩
  intro band hex
  obtain ⟨b, hb⟩ := hex
  obtain ⟨b₀, hb₀, hall⟩ := h.2 γ hγ i 0 a ⟨b, hb.1, rfl, hb.2.2⟩
  exact ⟨b₀, ⟨hb₀.1, hb.2.1, hb₀.2.2⟩, fun b' hb' => hall b' ⟨hb'.1, rfl, hb'.2.2⟩⟩

theorem mixeds_band_sum {ι₁ ι₂ : Type} {ng nfam d : ℕ} {grp₁ : ι₁ → Fin ng}
    {fam₁ : ι₁ → Fin nfam} {ht₁ : ι₁ → ℝ} {v₁ : ι₁ → Fin d → ℝ} {grp₂ : ι₂ → Fin ng}
    {fam₂ : ι₂ → Fin nfam} {ht₂ : ι₂ → ℝ} {v₂ : ι₂ → Fin d → ℝ} {N Q C₀ CA Lb : ℝ}
    (h₁ : CUpBandHypothesis grp₁ fam₁ ht₁ v₁ N Q C₀ CA Lb)
    (h₂ : CUpBandHypothesis grp₂ fam₂ ht₂ v₂ N Q C₀ CA Lb) (hdisj : ∀ x y, fam₁ x ≠ fam₂ y) :
    CUpBandHypothesis (Sum.elim grp₁ grp₂) (Sum.elim fam₁ fam₂) (Sum.elim ht₁ ht₂)
      (Sum.elim v₁ v₂) N Q C₀ CA Lb := by
  refine ⟨fun b => ?_, fun γ hγ i φ a => ?_⟩
  · cases b with
    | inl x => exact h₁.1 x
    | inr y => exact h₂.1 y
  intro band hex
  obtain ⟨b, hb⟩ := hex
  cases b with
  | inl x =>
    obtain ⟨b₀, hb₀, hall⟩ := h₁.2 γ hγ i φ a ⟨x, hb⟩
    refine ⟨Sum.inl b₀, hb₀, fun b' hb' => ?_⟩
    cases b' with
    | inl x' => exact hall x' hb'
    | inr y' => exact absurd (hb.2.1.trans hb'.2.1.symm) (hdisj x y')
  | inr y =>
    obtain ⟨b₀, hb₀, hall⟩ := h₂.2 γ hγ i φ a ⟨y, hb⟩
    refine ⟨Sum.inr b₀, hb₀, fun b' hb' => ?_⟩
    cases b' with
    | inl x' => exact absurd (hb'.2.1.trans hb.2.1.symm) (hdisj x' y)
    | inr y' => exact hall y' hb'

/-! ## The ordinary families -/

/-- Paper: `cllt:jointtree`, "the diagonal matrices `Q_a^{h-h'}` in an ordinary family": the
band hypothesis of the ordinary labels `(i, a, k)` (window `u = H_a + 1 + k`, coordinate
`(Q_a^{-u}, 0)`, height `u log_N Q_a`) with `C_A = 1`, `C₀ = 0`. -/
theorem mixeds_band_ord {ng r nfam : ℕ} (fa : Fin r → Fin nfam) (hfa : Function.Injective fa)
    (Qa Hh nO : Fin r → ℕ) {N Q Lb : ℝ} (hN : 1 < N) (hQa : ∀ a, 1 ≤ Qa a)
    (hht : ∀ a (k : Fin (nO a)), ((Hh a + 1 + k : ℕ) : ℝ) * Real.logb N (Qa a) ≤ Lb) :
    CUpBandHypothesis (Prod.fst : Fin ng × (Σ a : Fin r, Fin (nO a)) → Fin ng)
      (fun b => fa b.2.1) (fun b => ((Hh b.2.1 + 1 + b.2.2 : ℕ) : ℝ) * Real.logb N (Qa b.2.1))
      (fun b => mixedsOV (Qa b.2.1) (Hh b.2.1 + 1 + b.2.2)) N Q 0 1 Lb := by
  classical
  have hN0 : 0 < N := by linarith
  have hlog : ∀ a, 0 ≤ Real.logb N (Qa a) := fun a =>
    Real.logb_nonneg hN (by exact_mod_cast hQa a)
  refine ⟨fun b => ⟨mul_nonneg (Nat.cast_nonneg _) (hlog _), hht b.2.1 b.2.2⟩,
    fun γ hγ i φ a' => ?_⟩
  intro band hex
  have hne : (univ.filter band).Nonempty := by
    obtain ⟨b, hb⟩ := hex
    exact ⟨b, mem_filter.2 ⟨mem_univ _, hb⟩⟩
  obtain ⟨b₀, hb₀, hmax⟩ := exists_max_image (univ.filter band)
    (fun b : Fin ng × (Σ a : Fin r, Fin (nO a)) => Hh b.2.1 + 1 + (b.2.2 : ℕ)) hne
  have hb₀' : band b₀ := (mem_filter.1 hb₀).2
  refine ⟨b₀, hb₀', fun b hb => ?_⟩
  have hfam : b.2.1 = b₀.2.1 := hfa (hb.2.1.trans hb₀'.2.1.symm)
  have hle : Hh b.2.1 + 1 + (b.2.2 : ℕ) ≤ Hh b₀.2.1 + 1 + (b₀.2.2 : ℕ) :=
    hmax b (mem_filter.2 ⟨mem_univ _, hb⟩)
  set u := Hh b.2.1 + 1 + (b.2.2 : ℕ) with hu
  set u₀ := Hh b₀.2.1 + 1 + (b₀.2.2 : ℕ) with hu₀
  set Qb := Qa b₀.2.1 with hQb
  have hQb1 : (1 : ℝ) ≤ Qb := by exact_mod_cast hQa _
  have hQb0 : (0 : ℝ) < Qb := by linarith
  have hQbb : Qa b.2.1 = Qb := by rw [hfam]
  refine ⟨Matrix.diagonal (fun _ => ((Qb : ℤ) ^ (u₀ - u))), fun m n => ?_, ?_⟩
  · -- the entries
    have hpow : ((Qb : ℝ)) ^ (u₀ - u) ≤ N ^ (γ / 20) := by
      have hrp : ((Qb : ℝ)) ^ (u₀ - u) = N ^ (((u₀ - u : ℕ) : ℝ) * Real.logb N Qb) := by
        rw [mul_comm, Real.rpow_mul hN0.le, Real.rpow_logb hN0 (by linarith) hQb0,
          Real.rpow_natCast]
      rw [hrp]
      refine Real.rpow_le_rpow_of_exponent_le hN.le ?_
      have h1 := hb.2.2.1
      have h2 := hb₀'.2.2.2
      simp only at h1 h2
      rw [hQbb] at h1
      rw [Nat.cast_sub hle, sub_mul]
      linarith
    rw [Real.rpow_zero, mul_one, one_mul]
    by_cases hmn : m = n
    · subst hmn
      rw [Matrix.diagonal_apply_eq]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact hpow
    · rw [Matrix.diagonal_apply_ne _ hmn]
      simp only [Int.cast_zero, abs_zero]
      positivity
  · -- the coordinates
    rw [Matrix.diagonal_map (by simp)]
    funext m
    rw [Matrix.mulVec_diagonal]
    simp only [mixedsOV]
    rw [hQbb]
    split_ifs with hm
    · push_cast
      have hsplit : (Qb : ℝ) ^ u₀ = (Qb : ℝ) ^ (u₀ - u) * (Qb : ℝ) ^ u := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hQb0.ne'), one_mul]
    · rw [mul_zero]

/-! ## The ordinary parameters -/

/-- `Q/q < Q_a ≤ Q` and `Q_a ≥ 2`, for `Q = N^ε ≥ q`. -/
theorem mixeds_oq_facts {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hQ1 : 1 < costlQ ε N)
    (hqQ : (q : ℝ) ≤ costlQ ε N) :
    2 ≤ mixedsOQ q ε N ∧ (mixedsOQ q ε N : ℝ) ≤ costlQ ε N ∧
      costlQ ε N < q * mixedsOQ q ε N := by
  set Q := costlQ ε N with hQ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hQ0 : 0 < Q := by linarith
  set x := Real.logb q Q with hx
  have hx1 : 1 ≤ x := by
    rw [hx, ← Real.logb_self_eq_one hq1]
    exact (Real.logb_le_logb hq1 hq0 hQ0).mpr hqQ
  have hW1 : 1 ≤ mixedsOW q ε N := by
    unfold mixedsOW
    exact Nat.le_floor (by rw [Nat.cast_one]; exact hx1)
  have hqx : (q : ℝ) ^ x = Q := Real.rpow_logb hq0 hq1.ne' hQ0
  refine ⟨?_, ?_, ?_⟩
  · unfold mixedsOQ
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ mixedsOW q ε N := Nat.pow_le_pow_right (by omega) hW1
  · unfold mixedsOQ
    push_cast
    rw [← Real.rpow_natCast, ← hqx]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    exact Nat.floor_le (by linarith)
  · unfold mixedsOQ
    push_cast
    rw [← pow_succ', ← Real.rpow_natCast]
    calc Q = (q : ℝ) ^ x := hqx.symm
      _ < (q : ℝ) ^ ((mixedsOW q ε N + 1 : ℕ) : ℝ) := by
          refine Real.rpow_lt_rpow_of_exponent_lt hq1 ?_
          push_cast
          exact Nat.lt_floor_add_one x

/-- `N^c ≤ Q_a^{⌈c log_{Q_a} N⌉} ≤ Q_a N^c` and `⌈c log_{Q_a} N⌉ ≤ c log_{Q_a} N + 1`. -/
theorem mixeds_oh_facts {Qa : ℕ} (hQa : 2 ≤ Qa) {N : ℝ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    N ^ c ≤ (Qa : ℝ) ^ ⌈c * Real.logb Qa N⌉₊ ∧
      (Qa : ℝ) ^ ⌈c * Real.logb Qa N⌉₊ ≤ Qa * N ^ c ∧
      (⌈c * Real.logb Qa N⌉₊ : ℝ) ≤ c * Real.logb Qa N + 1 := by
  have hQ1 : (1 : ℝ) < Qa := by exact_mod_cast hQa
  have hQ0 : (0 : ℝ) < Qa := by linarith
  have hN0 : 0 < N := by linarith
  have hl : 0 ≤ Real.logb Qa N := Real.logb_nonneg hQ1 hN
  set y := c * Real.logb Qa N with hy
  have hy0 : 0 ≤ y := mul_nonneg hc hl
  have hQy : (Qa : ℝ) ^ y = N ^ c := by
    rw [hy, mul_comm, Real.rpow_mul hQ0.le, Real.rpow_logb hQ0 hQ1.ne' hN0]
  have hc1 := Nat.ceil_lt_add_one hy0
  refine ⟨?_, ?_, hc1.le⟩
  · rw [← hQy, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ1.le (Nat.le_ceil y)
  · rw [← hQy, ← Real.rpow_natCast]
    calc (Qa : ℝ) ^ (⌈y⌉₊ : ℝ) ≤ (Qa : ℝ) ^ (y + 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ1.le hc1.le
      _ = Qa * (Qa : ℝ) ^ y := by rw [Real.rpow_add hQ0, Real.rpow_one, mul_comm]

/-- `log_{Q_a} N ≤ 2/ε` for `Q_a ≥ N^{ε/2}`, and `log_N Q_a ≤ ε` for `Q_a ≤ N^ε`, and the
product of the two logarithms is one. -/
theorem mixeds_logb_facts {Qa : ℕ} (hQa : 2 ≤ Qa) {N ε : ℝ} (hN : 1 < N) (hε : 0 < ε)
    (hlo : N ^ (ε / 2) ≤ Qa) (hhi : (Qa : ℝ) ≤ N ^ ε) :
    Real.logb Qa N ≤ 2 / ε ∧ Real.logb N Qa ≤ ε ∧ Real.logb Qa N * Real.logb N Qa = 1 := by
  have hQ1 : (1 : ℝ) < Qa := by exact_mod_cast hQa
  have hQ0 : (0 : ℝ) < Qa := by linarith
  have hN0 : 0 < N := by linarith
  have hlN : 0 < Real.log N := Real.log_pos hN
  have hlQ : 0 < Real.log Qa := Real.log_pos hQ1
  have h1 : ε / 2 * Real.log N ≤ Real.log Qa := by
    rw [← Real.log_rpow hN0]; exact Real.log_le_log (by positivity) hlo
  have h2 : Real.log Qa ≤ ε * Real.log N := by
    rw [← Real.log_rpow hN0]; exact Real.log_le_log hQ0 hhi
  refine ⟨?_, ?_, ?_⟩
  · unfold Real.logb
    rw [div_le_div_iff₀ hlQ hε]
    nlinarith
  · unfold Real.logb
    rw [div_le_iff₀ hlN]
    linarith
  · unfold Real.logb
    field_simp

/-! ## The constants and the frame -/

/-- The constants of the case-Z shapes: `υ = min(1/10, κ/8)`, failure mass constant `1`, arc
constant `20`, `r + 1` families, `C₀ = 0`, `C_A`, `c_grid = 1/(∑ q_a + 1)`,
`L_b = (r+1)(L_* + 1)`. -/
def mixedsConsts (r s : ℕ) (hs : 1 ≤ s) (q : Fin r → ℕ) (CA Lstar : ℝ) (hCA : 0 ≤ CA)
    (hL : 0 < Lstar) : MixedShapeConsts where
  υ := min (1 / 10) (costsKappa s / 8)
  υ_pos := lt_min (by norm_num) (by have := costsKappa_pos hs; positivity)
  υ_le := min_le_left _ _
  slopeBound := 1
  C₁ := 20
  nfam := r + 1
  C₀ := 0
  C₀_nonneg := le_rfl
  CA := CA
  CA_nonneg := hCA
  cgrid := 1 / ((∑ a, (q a : ℝ)) + 1)
  cgrid_pos := by positivity
  Lb := (r + 1) * (Lstar + 1)
  Lb_pos := by positivity

/-- The ordinary labels `(i, a, k)`, `k < M_a − H_a`. -/
abbrev mixedsOrdL (ng r : ℕ) (q : Fin r → ℕ) (Lstar ε N : ℝ) : Type :=
  Fin ng × (Σ a : Fin r, Fin (mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N))

/-- The window index `u = H_a + 1 + k` of an ordinary label. -/
def mixedsOU {ng r : ℕ} {q : Fin r → ℕ} {Lstar ε N : ℝ} (b : mixedsOrdL ng r q Lstar ε N) : ℕ :=
  mixedsOH (q b.2.1) ε N + 1 + b.2.2

/-- Paper: `cllt:jointtree`, the upper frame of case Z: the Zeckendorf labels `(i, k)` of
`COst` (shape `sh`) and the ordinary labels `(i, a, k)`. -/
def mixedsFrame (sh : COstLShape) (r : ℕ) (q : Fin r → ℕ) (Lstar ε N : ℝ)
    (hne : 0 < costlUpperCount sh ε) : MixedFrame sh.ng (r + 1) where
  L := (Fin sh.ng × Fin (costlUpperCount sh ε)) ⊕ mixedsOrdL sh.ng r q Lstar ε N
  instNonempty := ⟨Sum.inl (⟨0, by have := sh.g₀.2; omega⟩, ⟨0, hne⟩)⟩
  grp := Sum.elim Prod.fst Prod.fst
  fam := Sum.elim (fun _ => 0) (fun b => b.2.1.succ)
  ht := Sum.elim (fun b => ε * ((costlH ε + 1 + b.2 : ℕ) : ℝ))
    (fun b => (mixedsOU b : ℝ) * Real.logb N (mixedsOQ (q b.2.1) ε N))
  v := Sum.elim (costlUpperV mixedZeckA sh ε N)
    (fun b => mixedsOV (mixedsOQ (q b.2.1) ε N) (mixedsOU b))
  R := Sum.elim (fun _ => ⌈costlQ ε N ^ (5 : ℕ)⌉₊) (fun b => mixedsOQ (q b.2.1) ε N)

/-- The number of Zeckendorf upper labels is positive for `L_* ≥ 3`, `ε ≤ 1`. -/
theorem mixeds_upperCount_pos (sh : COstLShape) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 3 ≤ sh.Lstar) : 0 < costlUpperCount sh ε := by
  unfold costlUpperCount costlM costlH
  have h : 1 / ε + 2 ≤ sh.Lstar / ε := by
    rw [div_add' _ _ _ hε.ne', div_le_div_iff_of_pos_right hε]; linarith
  have h2 : ⌈1 / ε⌉₊ + 2 ≤ ⌈sh.Lstar / ε⌉₊ := by
    have := Nat.ceil_mono h
    rwa [Nat.ceil_add_ofNat (by positivity)] at this
  omega

/-- Paper: Table `cllt:upper-parameter-table`: the frame of case Z satisfies the hypotheses of
`c:upper-tree`, for `N^{ε/2} ≥ q_a`, `ε ≤ 1`, `ng ≤ 2`, `C_A ≥ 1` the band constant of `COst`
and `L_b = (r+1)(L_*+1)`. -/
theorem mixeds_frameOK (sh : COstLShape) (hng : sh.ng ≤ 2) (r : ℕ) (q : Fin r → ℕ)
    (hq : ∀ a, 2 ≤ q a) {ε N CA : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 1 < N)
    (hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2)) (hL3 : 3 ≤ sh.Lstar)
    (hCA : ∀ Lb : ℝ, (∀ k : Fin (costlUpperCount sh ε), ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ Lb) →
      CUpBandHypothesis (Prod.fst : Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.ng)
        (fun _ => (0 : Fin 1)) (fun b => ε * ((costlH ε + 1 + b.2 : ℕ) : ℝ))
        (costlUpperV mixedZeckA sh ε N) N (costlQ ε N) 0 CA
        ((r + 1) * (sh.Lstar + 1))) (hCA1 : 1 ≤ CA) :
    MixedFrameOK (mixedsFrame sh r q sh.Lstar ε N
        (mixeds_upperCount_pos sh hε hε1 hL3)) N (costlQ ε N) ε 0 CA
      (1 / ((∑ a, (q a : ℝ)) + 1)) ((r + 1) * (sh.Lstar + 1)) := by
  set Lstar := sh.Lstar with hLs
  set Q := costlQ ε N with hQdef
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < Q := by rw [hQdef, costlQ]; exact Real.one_lt_rpow hN hε
  have hQ0 : 0 < Q := by linarith
  have hNε2 : N ^ (ε / 2) ≤ Q := by
    rw [hQdef, costlQ]; exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
  have hNε : N ^ (ε / 2) * N ^ (ε / 2) = Q := by
    rw [← Real.rpow_add hN0, hQdef, costlQ]; ring_nf
  have hqQ : ∀ a, (q a : ℝ) ≤ Q := fun a => (hqN a).trans hNε2
  have hoq := fun a => mixeds_oq_facts (hq a) hQ1 (hqQ a)
  -- `Q_a ≥ N^{ε/2}`
  have hQalo : ∀ a, N ^ (ε / 2) ≤ (mixedsOQ (q a) ε N : ℝ) := by
    intro a
    obtain ⟨-, -, h3⟩ := hoq a
    have hq0 : (0 : ℝ) < q a := by have := hq a; positivity
    have h4 : (q a : ℝ) * N ^ (ε / 2) ≤ Q := by
      rw [← hNε]; exact mul_le_mul_of_nonneg_right (hqN a) (by positivity)
    have : (q a : ℝ) * N ^ (ε / 2) < q a * mixedsOQ (q a) ε N := lt_of_le_of_lt h4 h3
    exact (lt_of_mul_lt_mul_left this hq0.le).le
  have hlog := fun a => mixeds_logb_facts (hoq a).1 hN hε (hQalo a)
    ((hoq a).2.1.trans (le_of_eq rfl))
  have hLs0 : (0 : ℝ) ≤ Lstar := by linarith
  -- heights of the Zeckendorf labels
  have hM : (costlM Lstar ε : ℝ) ≤ Lstar / ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hZht : ∀ k : Fin (costlUpperCount sh ε), ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤
      (r + 1) * (Lstar + 1) := by
    intro k
    have hk : (k : ℕ) < costlM Lstar ε - costlH ε := k.2
    have hle : costlH ε + 1 + (k : ℕ) ≤ costlM Lstar ε := by omega
    have : ((costlH ε + 1 + k : ℕ) : ℝ) ≤ Lstar / ε + 1 := (Nat.cast_le.mpr hle).trans hM
    calc ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ ε * (Lstar / ε + 1) :=
          mul_le_mul_of_nonneg_left this hε.le
      _ = Lstar + ε := by field_simp
      _ ≤ 1 * (Lstar + 1) := by linarith
      _ ≤ (r + 1) * (Lstar + 1) := by
          gcongr; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  -- heights of the ordinary labels
  have hOht : ∀ a (k : Fin (mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N)),
      ((mixedsOH (q a) ε N + 1 + k : ℕ) : ℝ) * Real.logb N (mixedsOQ (q a) ε N) ≤
        (r + 1) * (Lstar + 1) := by
    intro a k
    have hk := k.2
    have hle : mixedsOH (q a) ε N + 1 + (k : ℕ) ≤ mixedsOM (q a) Lstar ε N := by omega
    obtain ⟨-, -, hMa⟩ := mixeds_oh_facts (hoq a).1 hN.le hLs0
    have hMa' : (mixedsOM (q a) Lstar ε N : ℝ) ≤
        Lstar * Real.logb (mixedsOQ (q a) ε N) N + 1 := hMa
    obtain ⟨-, hl2, hl3⟩ := hlog a
    have hl0 : 0 ≤ Real.logb N (mixedsOQ (q a) ε N) :=
      Real.logb_nonneg hN (by exact_mod_cast (show 1 ≤ mixedsOQ (q a) ε N by
        have := (hoq a).1; omega))
    calc ((mixedsOH (q a) ε N + 1 + k : ℕ) : ℝ) * Real.logb N (mixedsOQ (q a) ε N)
        ≤ (Lstar * Real.logb (mixedsOQ (q a) ε N) N + 1) *
            Real.logb N (mixedsOQ (q a) ε N) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hle).trans hMa') hl0
      _ = Lstar + Real.logb N (mixedsOQ (q a) ε N) := by
          rw [add_mul, mul_assoc, hl3, mul_one, one_mul]
      _ ≤ 1 * (Lstar + 1) := by linarith
      _ ≤ (r + 1) * (Lstar + 1) := by
          gcongr; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  refine ⟨?_, ?_, ?_⟩
  · -- the band hypothesis
    have hZ := mixeds_band_const (hCA _ hZht) (0 : Fin (r + 1))
    have hO := mixeds_band_ord (ng := sh.ng) (Q := Q) (fun a : Fin r => a.succ)
      (Fin.succ_injective r) (fun a => mixedsOQ (q a) ε N) (fun a => mixedsOH (q a) ε N)
      (fun a => mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N) hN
      (fun a => by have := (hoq a).1; omega) hOht
    have hO' := mixeds_band_mono hO hN0.le hQ0.le hCA1 le_rfl
    exact mixeds_band_sum hZ hO' fun x y => (Fin.succ_ne_zero y.2.1).symm
  · -- the number of labels
    show (Fintype.card ((Fin sh.ng × Fin (costlUpperCount sh ε)) ⊕
      mixedsOrdL sh.ng r q Lstar ε N) : ℝ) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    have hUC : (costlUpperCount sh ε : ℝ) ≤ Lstar / ε + 1 := by
      have : costlUpperCount sh ε ≤ costlM Lstar ε := Nat.sub_le _ _
      exact (Nat.cast_le.mpr this).trans hM
    have hnO : ∀ a, ((mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N : ℕ) : ℝ) ≤
        2 * Lstar / ε + 1 := by
      intro a
      obtain ⟨-, -, hMa⟩ := mixeds_oh_facts (hoq a).1 hN.le hLs0
      have hMa' : (mixedsOM (q a) Lstar ε N : ℝ) ≤
          Lstar * Real.logb (mixedsOQ (q a) ε N) N + 1 := hMa
      have h1 : ((mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N : ℕ) : ℝ) ≤
          mixedsOM (q a) Lstar ε N := Nat.cast_le.mpr (Nat.sub_le _ _)
      have h2 : Lstar * Real.logb (mixedsOQ (q a) ε N) N ≤ Lstar * (2 / ε) :=
        mul_le_mul_of_nonneg_left (hlog a).1 hLs0
      have h3 : Lstar * (2 / ε) = 2 * Lstar / ε := by ring
      linarith
    have hsum : ∑ a, ((mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N : ℕ) : ℝ) ≤
        r * (2 * Lstar / ε + 1) := by
      calc ∑ a, ((mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N : ℕ) : ℝ)
          ≤ ∑ _a : Fin r, (2 * Lstar / ε + 1) := Finset.sum_le_sum fun a _ => hnO a
        _ = r * (2 * Lstar / ε + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hng' : (sh.ng : ℝ) ≤ 2 := by exact_mod_cast hng
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hLε : 0 ≤ Lstar / ε := by positivity
    have hUC0 : (0 : ℝ) ≤ costlUpperCount sh ε := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ ∑ a, ((mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hinv : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have e4 : 4 * ((r + 1) * (Lstar + 1)) / ε = 4 * (r + 1) * (Lstar / ε) + 4 * (r + 1) * (1 / ε) := by
      field_simp
    rw [e4]
    have hb1 : (sh.ng : ℝ) * costlUpperCount sh ε ≤ 2 * (Lstar / ε + 1) :=
      mul_le_mul hng' hUC hUC0 (by norm_num)
    have hb2 : (sh.ng : ℝ) * ∑ a, ((mixedsOM (q a) Lstar ε N - mixedsOH (q a) ε N : ℕ) : ℝ) ≤
        2 * (r * (2 * Lstar / ε + 1)) := mul_le_mul hng' hsum hs0 (by norm_num)
    have e5 : 2 * Lstar / ε = 2 * (Lstar / ε) := by ring
    rw [e5] at hb2
    nlinarith
  · -- the grid denominators
    have hS1 : (1 : ℝ) ≤ (∑ a, (q a : ℝ)) + 1 := by
      have : (0 : ℝ) ≤ ∑ a, (q a : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    have hcg0 : 0 < 1 / ((∑ a, (q a : ℝ)) + 1) := by positivity
    have hcg1 : 1 / ((∑ a, (q a : ℝ)) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hS1
    have hQ10 : Q ≤ Q ^ (10 : ℕ) := le_self_pow₀ hQ1.le (by norm_num)
    intro b
    cases b with
    | inl x =>
      show 1 / ((∑ a, (q a : ℝ)) + 1) * Q ≤ (⌈Q ^ (5 : ℕ)⌉₊ : ℝ) ∧
        (⌈Q ^ (5 : ℕ)⌉₊ : ℝ) ≤ 2 * Q ^ 10
      have h5 : Q ≤ Q ^ (5 : ℕ) := le_self_pow₀ hQ1.le (by norm_num)
      have h510 : Q ^ (5 : ℕ) ≤ Q ^ (10 : ℕ) := pow_le_pow_right₀ hQ1.le (by norm_num)
      have h1 : (1 : ℝ) ≤ Q ^ (10 : ℕ) := one_le_pow₀ hQ1.le
      constructor
      · calc 1 / ((∑ a, (q a : ℝ)) + 1) * Q ≤ 1 * Q := mul_le_mul_of_nonneg_right hcg1 hQ0.le
          _ ≤ Q ^ (5 : ℕ) := by rw [one_mul]; exact h5
          _ ≤ _ := Nat.le_ceil _
      · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Q ^ (5 : ℕ) by positivity)
        linarith
    | inr y =>
      show 1 / ((∑ a, (q a : ℝ)) + 1) * Q ≤ (mixedsOQ (q y.2.1) ε N : ℝ) ∧
        (mixedsOQ (q y.2.1) ε N : ℝ) ≤ 2 * Q ^ 10
      obtain ⟨-, h2, h3⟩ := hoq y.2.1
      have hqa : (q y.2.1 : ℝ) ≤ (∑ a, (q a : ℝ)) + 1 := by
        have := Finset.single_le_sum (f := fun a => (q a : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ y.2.1)
        linarith
      have hq0 : (0 : ℝ) < q y.2.1 := by have := hq y.2.1; positivity
      constructor
      · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
        calc Q ≤ q y.2.1 * mixedsOQ (q y.2.1) ε N := h3.le
          _ ≤ ((∑ a, (q a : ℝ)) + 1) * mixedsOQ (q y.2.1) ε N :=
              mul_le_mul_of_nonneg_right hqa (Nat.cast_nonneg _)
          _ = _ := mul_comm _ _
      · linarith

end GelfondSarnak.LocalLaws
