import GelfondSarnak.AutomaticOrbits.DilationPowerCases
import GelfondSarnak.AutomaticOrbits.ComparePolyFamily
import GelfondSarnak.Transfer.RationalAffineWords

/-!
# The affine case `s = 1` of `F2`/`F3`

Paper, `appendices/integer-fixed.tex`: "For `s = 1` take exactly the affine Type I grid
of §`b:affine-models`, with `m₁ = 1`, `τ_I = 1/1000`, all `h_{b,a} = 10`, `h_* = ⌈5 log_Q N⌉`, and
`0 < ε₀ ≤ 10^{-6} Λ₀`. Take `d₀ = R₀ = 1`, `M₀ = ∏ M_a`. The slope and leading coefficient both
equal `A L` with zero residual, giving (ii). Choose `L ∈ [X^{1/4}, 2X^{1/4})` by the counting
argument there […] Test (iv) is empty. The translation costs `O(X^{1/4}(N^2+T)/X)`."

The grid, the data `U(z) = A(n + Lz)` and the counting argument are those of the rational-affine
Type-I estimate (`Transfer.exists_typeI_rationalAffine_estimate`, `appendices/integer-affine.tex`):
`Transfer.eventually_rationalAffineGrid`, `Transfer.rationalAffineDatum` (with `B = 1`, `β = 0`,
multiplier one) and `Transfer.eventually_rationalAffine_bad_proportion_le` are used unchanged at the
admissible `ε`; the derivation of the root and lower tests from a good `L` is copied from the proof
of `Transfer.exists_typeI_rationalAffine_estimate`. The window length is `1000(B₀ + 3) + 12`, so
that the full ranges dominate the readouts `p U(n) + C + b_a`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter Polynomial
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- An affine integer-valued polynomial `P = A x + C` has an integer leading coefficient. -/
theorem dil_affine_leading_int {P : Polynomial ℚ} (hPint : IntegerValued P) (hP : DilAffine P)
    (hlc : 0 < P.leadingCoeff) :
    ∃ A : ℤ, ((A : ℤ) : ℝ) = (P.leadingCoeff : ℝ) ∧ 0 < A := by
  have hs : P.natDegree = 1 := hP
  have e1 := dil_eval_pure (Or.inr hP) ((1 : ℕ) : ℝ)
  have e0 := dil_eval_pure (Or.inr hP) ((0 : ℕ) : ℝ)
  rw [cmp_eval_map_natCast hPint] at e1 e0
  refine ⟨intEval P 1 - intEval P 0, ?_, ?_⟩
  · push_cast
    rw [e1, e0, hs]
    push_cast
    ring
  · have hR : (0 : ℝ) < ((intEval P 1 - intEval P 0 : ℤ) : ℝ) := by
      push_cast
      rw [e1, e0, hs]
      push_cast
      have : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlc
      linarith
    exact_mod_cast hR

/-- Pairwise multiplicative independence of the bases. -/
theorem dil_independent_pairs {t : ℕ} {q : Fin t → ℕ} (hind : MulIndependentBases q) :
    ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (q a) (q b) := by
  rintro a b hab ⟨m, n, hm, hn, h⟩
  have := hind a b hab m n h
  omega

/-- The full window range in base `a` dominates `N^{L_*}`. (Copied from the proof of
`Transfer.exists_typeI_rationalAffine_estimate`.) -/
theorem dil_window_le_upper {shape : LocalShape} (fixed : LocalFixed shape) {epsilon N : ℝ}
    (hN : 1 ≤ N) (a : Fin shape.baseCount) (hQa : 2 ≤ localBaseRadix fixed epsilon N a) :
    N ^ fixed.windowLength ≤
      (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
  have hNpos : 0 < N := by linarith
  have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a := by
    have : (2 : ℝ) ≤ localBaseRadix fixed epsilon N a := by exact_mod_cast hQa
    linarith
  have hlogQa : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hQa)
  have hwin : 0 ≤ fixed.windowLength := by
    have h1 := fixed.windowLength_large fixed.reference.2.1
    have h2 := fixed.heightScale_pos fixed.reference.2.1
    linarith
  have hceil_le : fixed.windowLength *
      (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) ≤
      (localUpperHeight fixed epsilon N a : ℝ) := by
    unfold localUpperHeight
    let x : ℝ := fixed.windowLength *
      (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))
    have h0 : 0 ≤ Int.ceil x := Int.ceil_nonneg (mul_nonneg hwin
      (div_nonneg (Real.log_nonneg hN) hlogQa.le))
    have hc : ((Int.ceil x).toNat : ℝ) = (Int.ceil x : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    change x ≤ ((Int.ceil x).toNat : ℝ)
    rw [hc]
    exact Int.le_ceil x
  rw [Real.rpow_def_of_pos hNpos, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hceil_le hlogQa.le
  have heq : Real.log (localBaseRadix fixed epsilon N a : ℝ) *
      (fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))) =
      Real.log N * fixed.windowLength := by field_simp
  linarith

/-- `m (A n) ≤ (p A) X` for `m ≤ p`, `n ≤ X`. -/
theorem dil_affine_term_le {m p A n X : ℝ} (hm : m ≤ p) (hn : n ≤ X) (hn0 : 0 ≤ n)
    (hA : 0 ≤ A) (hm0 : 0 ≤ m) : m * (A * n) ≤ (p * A) * X :=
  calc m * (A * n) ≤ p * (A * X) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_left hn hA) (mul_nonneg hA hn0) (hm0.trans hm)
    _ = (p * A) * X := by ring

/-- The elementary size bound of the readouts: `u + (c + b) < X^{B₀+2}` for `u ≤ K X`,
`|b| ≤ X^{B₀}` and `K + |c| + 1 < X`. -/
theorem dil_lin_bound {X B₀ K c b u : ℝ} (hX1 : 1 ≤ X) (hB₀ : 0 < B₀) (hK : 0 ≤ K)
    (hu : u ≤ K * X) (hb : |b| ≤ X ^ B₀) (hXlin : K + |c| + 1 < X) :
    u + (c + b) < X ^ (B₀ + 2) := by
  have hXpos : 0 < X := by linarith
  have hY : 1 ≤ X ^ (B₀ + 1) := Real.one_le_rpow hX1 (by linarith)
  have hXY : X ≤ X ^ (B₀ + 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (1 : ℝ) ≤ B₀ + 1 by linarith)
  have hBY : X ^ B₀ ≤ X ^ (B₀ + 1) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h1 : u ≤ K * X ^ (B₀ + 1) := hu.trans (mul_le_mul_of_nonneg_left hXY hK)
  have h2 : c ≤ |c| * X ^ (B₀ + 1) := (le_abs_self c).trans (le_mul_of_one_le_right
    (abs_nonneg c) hY)
  have h3 : b ≤ X ^ (B₀ + 1) := (le_abs_self b).trans (hb.trans hBY)
  have hlt : (K + |c| + 1) * X ^ (B₀ + 1) < X * X ^ (B₀ + 1) :=
    mul_lt_mul_of_pos_right hXlin (by positivity)
  have heq : X * X ^ (B₀ + 1) = X ^ (B₀ + 2) := by
    have h := Real.rpow_add hXpos 1 (B₀ + 1)
    rw [Real.rpow_one, show (1 : ℝ) + (B₀ + 1) = B₀ + 2 by ring] at h
    exact h.symm
  have hsum : u + (c + b) ≤ (K + |c| + 1) * X ^ (B₀ + 1) := by
    have : (K + |c| + 1) * X ^ (B₀ + 1) = K * X ^ (B₀ + 1) + |c| * X ^ (B₀ + 1) +
      X ^ (B₀ + 1) := by ring
    rw [this]
    linarith
  linarith

/-- Paper: `integer-fixed.tex`, the affine case of the arithmetic preparation of
`F2`/`F3`. -/
theorem dilAffineModel_holds : DilAffineModelStatement := by
  intro t q hq hind sel P hPint hdeg hlc hP B₀ hB₀
  have hs : P.natDegree = 1 := hP
  obtain ⟨A, hAR, hApos⟩ := dil_affine_leading_int hPint hP hlc
  let bases : DistinctBases := (cmpGlobalData q hq hind sel 1).bases
  let gdata := rationalAffineGlobalData bases
  let shape := globalLocalShape gdata 1 1 le_rfl (Or.inl rfl)
  let windowLen : ℝ := 1000 * (B₀ + 3) + 12
  have hwin : 11 < windowLen := by dsimp only [windowLen]; linarith
  let fixed := rationalAffineLocalFixed shape sel windowLen hwin
  let model : DilTwoModel :=
    { shape := shape
      fixed := fixed
      groups_eq := rfl
      positionCount_eq := fun _ => rfl
      retained_eq := rfl }
  let labels : DilPowerShape q sel :=
    { model := model
      mach := fun a => a
      mach_bijective := Function.bijective_id
      base_eq := fun _ => rfl
      reference_mach := rfl }
  have hindepShape : ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (shape.base a) (shape.base b) :=
    dil_independent_pairs hind
  have hgap : 0 < baseSeparationGap bases :=
    baseSeparationGap_pos (bases := bases) (dil_independent_pairs hind)
  let cap : ℝ := min (1 / 200) (baseSeparationGap bases / 100)
  refine ⟨labels, cap, lt_min (by norm_num) (by positivity), ?_⟩
  intro ε hε hεcap cubeCap copyCap
  have heps200 : ε ≤ 1 / 200 := hεcap.trans (min_le_left _ _)
  have hepsSep : ε ≤ baseSeparationGap bases / 100 := hεcap.trans (min_le_right _ _)
  refine ⟨0, fun p p' hp hp' _ hlt => ?_⟩
  have hgridEv := eventually_rationalAffineGrid fixed hε (heps200.trans (by norm_num))
    (fun _ => rfl)
  have hbadEv := eventually_rationalAffine_bad_proportion_le (shape := shape) sel windowLen hwin
    hε heps200 hindepShape hepsSep hApos (le_refl 1)
  have hN_tend : Tendsto (fun X : ℝ => X ^ rationalAffineTauI) atTop atTop :=
    tendsto_rpow_atTop (by unfold rationalAffineTauI; norm_num)
  let c0 : ℝ := (P.coeff 0 : ℝ)
  have hr (e : ℝ) (he : 0 < e) (c : ℝ) : ∀ᶠ X : ℝ in atTop, c ≤ X ^ e :=
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop c)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((hN_tend.eventually hgridEv).and
    ((hN_tend.eventually hbadEv).and ((hN_tend.eventually (eventually_ge_atTop (2 : ℝ))).and
      ((eventually_ge_atTop (256 : ℝ)).and ((hr (3 / 20) (by norm_num) 2).and
        (eventually_gt_atTop ((p : ℝ) * (A : ℝ) + |c0| + 1)))))))
  refine ⟨rationalAffineTauI, 1 / 2, 8, X₀, by unfold rationalAffineTauI; norm_num,
    by norm_num, ?_⟩
  intro X hX hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨hgridEx, hbadProp, hN2, hX256, hX320, hXlin⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set N : ℝ := X ^ rationalAffineTauI with hNdef
  have hNpos : 0 < N := by linarith
  obtain ⟨grid, hlow, hTlb, hTub, hQub, hQlb, hQa2, hQaUb, hQaLb, hup_le⟩ := hgridEx
  set Q : ℕ := localRadix fixed ε N with hQdef
  have hQref : localBaseRadix fixed ε N sel = Q := Drawing.localBaseRadix_reference fixed ε N
  have hQ2 : 2 ≤ Q := by rw [← hQref]; exact hQa2 sel
  -- the choice of `L ∈ [W, 2W)`
  let W : ℕ := Nat.floor (X ^ (1 / 4 : ℝ))
  have hX4 : 4 ≤ X ^ (1 / 4 : ℝ) := by
    have h256 : (256 : ℝ) ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX256 (by norm_num)
    have heq : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hW_lb : X ^ (1 / 4 : ℝ) / 2 ≤ (W : ℝ) := by
    have := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ)); linarith
  have hW2 : 2 ≤ W := Nat.le_floor (by norm_num; linarith)
  have hWlb : N ^ (100 : ℝ) ≤ (W : ℝ) := by
    have hN100 : N ^ (100 : ℝ) = X ^ (1 / 10 : ℝ) := by
      rw [hNdef, ← Real.rpow_mul hXpos.le]; unfold rationalAffineTauI; norm_num
    have hsplit : X ^ (1 / 4 : ℝ) = X ^ (1 / 10 : ℝ) * X ^ (3 / 20 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    rw [hN100]
    have hpos10 : 0 < X ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hXpos _
    nlinarith
  have hm1 : ((1 : ℕ) : ℝ) ≤ N ^ (1 / 10 : ℝ) := by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hprop := hbadProp grid hlow hTlb hTub hQub hQlb hQa2 hup_le 1 le_rfl hm1 (fun _ => 1)
    W W (by omega) hWlb
  have hQ_inv_lt1 : ((Q : ℝ))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < Q by omega))
  have hexL : ∃ L ∈ Finset.Ico W (W + W),
      ¬ rationalAffineBadParam (shape := shape) sel windowLen hwin grid A 1 1 (fun _ => 1) L := by
    by_contra hnone
    push Not at hnone
    have hfull : (Finset.Ico W (W + W)).filter (fun v =>
        rationalAffineBadParam (shape := shape) sel windowLen hwin grid A 1 1 (fun _ => 1) v) =
        Finset.Ico W (W + W) :=
      Finset.filter_eq_self.mpr hnone
    rw [hfull, Nat.card_Ico, show W + W - W = W by omega,
      div_self (by exact_mod_cast (show W ≠ 0 by omega))] at hprop
    linarith
  obtain ⟨L, hLmem, hLgood⟩ := hexL
  have hL1 : 1 ≤ L := by have := (Finset.mem_Ico.mp hLmem).1; omega
  have hL_ub : (L : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
    have h1 : (L : ℝ) < 2 * (W : ℝ) := by
      have hLt : L < W + W := (Finset.mem_Ico.mp hLmem).2
      have hLt' : (L : ℝ) < ((W + W : ℕ) : ℝ) := Nat.cast_lt.mpr hLt
      push_cast at hLt'; linarith
    have h2 : (W : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    linarith
  -- the data `U(z) = A (n + L z)` at the origins `n ∈ [m₁, m₂]`, mass `1/X`
  let K : ℕ := m₂ + 1 - m₁
  have htw : (Polynomial.C θ * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  let datum : Fin K → LocalDatum shape := fun i =>
    rationalAffineDatum shape rfl rfl hApos Nat.one_pos 0 (fun _ => 1) (fun _ => le_rfl)
      (m₁ + i.val) L hL1 (Polynomial.C θ * Polynomial.X) htw
  let data : LocalData shape K :=
    { mass := fun _ => X⁻¹
      mass_nonneg := fun _ => inv_nonneg.mpr hXpos.le
      datum := datum }
  have hKX : (K : ℝ) ≤ X := by
    have : K ≤ m₂ := by omega
    exact (Nat.cast_le.mpr this).trans hm₂
  have hmass : (∑ i : Fin K, data.mass i) ≤ fixed.massBound := by
    change (∑ _i : Fin K, X⁻¹) ≤ 6
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_iff₀ hXpos]
    linarith
  have hlead : ∀ (i : Fin K) (g : Fin shape.groups),
      (datum i).leading g = (A : ℝ) / ((1 : ℕ) : ℝ) * ((1 : ℕ) * L : ℝ) := by
    intro i g
    simp only [datum, rationalAffineDatum, Nat.cast_one]
    ring
  -- Verify root and slope tests from ¬ rationalAffineBadParam (copied from the proof of
  -- `Transfer.exists_typeI_rationalAffine_estimate`)
  have hroot : ∀ i : Fin K, LocalRootTests grid (datum i) := by
    intro i
    simp only [LocalRootTests, show shape.degree = 1 from rfl, ite_true]
    refine ⟨rfl, fun g a h hh1 hh2 k l hk hl1 hl2 => ?_⟩
    by_contra hlt; push Not at hlt
    apply hLgood; left
    refine ⟨g, a, h, hh1, hh2, k, l, hk, hl1, hl2, ?_⟩
    have hexpr : localRootExpression grid (datum i) g a h k l =
        (k : ℝ) * ((A : ℝ) / ((1 : ℕ) : ℝ) * ((1 : ℕ) * L : ℝ)) /
          (localBaseRadix fixed ε N a : ℝ) ^ h +
        (l : ℝ) * ((A : ℝ) / ((1 : ℕ) : ℝ) * ((1 : ℕ) * L : ℝ)) / (grid.targetModulus : ℝ) := by
      unfold localRootExpression
      rw [hlead i g, hlead i fixed.reference.1]
      simp only [datum, rationalAffineDatum, Nat.cast_one, one_pow, one_mul]
    rw [hexpr] at hlt
    have hg_eq : g = fixed.reference.1 := Fin.ext (by
      have := g.isLt; have := fixed.reference.1.isLt; have : shape.groups = 1 := rfl; omega)
    rw [hg_eq]
    dsimp only [fixed] at hlt ⊢
    try simp only [ite_true]
    exact hlt
  let slopes : LocalSlopes shape K N := fun i _ label => (data.datum i).leading label.1
  have hslope : LocalSlopeTests grid data slopes := by
    refine ⟨∅, ?_, ?_⟩
    · simp only [localEventMass, Finset.notMem_empty, ite_false, Finset.sum_const_zero,
        zero_div, mul_zero]
      exact div_nonneg fixed.badBound_pos.le (Nat.cast_nonneg _)
    intro i _ x _ label h hh1 hh2
    have hlead' : slopes i x label = (A : ℝ) / ((1 : ℕ) : ℝ) * ((1 : ℕ) * L : ℝ) :=
      hlead i label.1
    have hleadRef : slopes i x fixed.reference =
        (A : ℝ) / ((1 : ℕ) : ℝ) * ((1 : ℕ) * L : ℝ) := hlead i _
    constructor
    · intro hnear k hk1 hk2
      by_contra hlt; push Not at hlt
      apply hLgood; right; left
      have ha_eq : label.2.1 = sel := (fixed.retained_group_base label hnear.1).2
      refine ⟨h, hh1, hh2.trans_eq (congrArg grid.lowerHeight ha_eq), hnear.2, k, hk1, hk2, ?_⟩
      rw [hlead'] at hlt
      simpa [ha_eq] using hlt
    · intro hnot k l hk1 hk2 hl1 hl2
      by_contra hlt; push Not at hlt
      apply hLgood; right; right
      have hnot' : ¬ (label.1 = fixed.reference.1 ∧ label.2.1 = sel ∧
          |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8) := by
        rintro ⟨hg, ha, hd⟩
        apply hnot; refine ⟨?_, hd⟩
        have hmem : label = fixed.reference := by
          rcases label with ⟨lg, la, lj⟩
          dsimp only at hg ha
          have h1 : lj.val = 0 := Nat.lt_one_iff.mp lj.isLt
          have h2 : fixed.reference.2.2.val = 0 := Nat.lt_one_iff.mp fixed.reference.2.2.isLt
          refine Prod.ext hg (Sigma.ext ha ?_)
          exact (Fin.heq_ext_iff (congrArg shape.positionCount ha)).mpr (h1.trans h2.symm)
        rw [hmem]; exact fixed.reference_mem
      refine ⟨label.1, label.2.1, h, hh1, hh2, hnot', k, l, hk1, hk2, hl1, hl2, ?_⟩
      have hlg_eq : label.1 = fixed.reference.1 := Fin.ext (by
        have := label.1.isLt; have := fixed.reference.1.isLt; have : shape.groups = 1 := rfl
        omega)
      rw [hlead', hleadRef] at hlt
      rw [hlg_eq]
      dsimp only [fixed] at hlt ⊢
      try simp only [ite_true]
      exact hlt
  have haffine : DilTwoExactAffineForm grid data slopes := by
    intro i _ x
    refine ⟨fun label _ => rfl, fun z _ _ label t _ => ⟨0, ?_⟩⟩
    simp only [slopes, data, datum, rationalAffineDatum, eval_add, eval_mul, eval_C, eval_X,
      Nat.cast_one, Int.cast_zero, zero_mul, add_zero]
    ring
  have htests : DilTwoHypotheses grid data :=
    ⟨fun _ _ => rfl, hmass, fun i _ => ⟨by
      change ((1 : ℕ) : ℝ) ≤ Real.rpow N (19 / 25 : ℝ)
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by linarith) (by norm_num), hroot i⟩,
      ⟨slopes, haffine, hslope⟩, rationalAffine_localOffsetTests sel windowLen hwin grid data⟩
  let configuration : DilTwoConfiguration (labels.model.template ε hε cubeCap copyCap) X
      rationalAffineTauI :=
    { scale := N
      scale_ge_two := hN2
      scale_lower := le_rfl
      grid := grid
      count := K
      data := data
      tests := htests
      shiftC := fun _ => dilPowerShift labels P b
      shiftD := fun _ => dilPowerShift labels P b }
  -- sizes of the samples
  let Z := localOuterLength N
  let T := localInnerLength fixed ε N
  have hZ1 : 1 ≤ Z := by
    dsimp [Z, localOuterLength]
    have h1R : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    have h1 : (1 : ℤ) ≤ Int.floor (N ^ 2) := Int.le_floor.mpr (by simpa using h1R)
    omega
  have hT1 : 1 ≤ T := by
    dsimp [T, localInnerLength]; exact Nat.one_le_pow 300 Q (by omega)
  have hZ_ub : (Z : ℝ) ≤ N ^ (2 : ℝ) := by
    dsimp [Z, localOuterLength]
    have : 0 ≤ Int.floor (N ^ 2) := Int.floor_nonneg.mpr (by positivity)
    have h1 : ((Int.floor (N ^ 2)).toNat : ℝ) = (Int.floor (N ^ 2) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg this
    rw [h1]; simpa [Real.rpow_natCast] using Int.floor_le (N ^ 2)
  have hT_ub : (T : ℝ) ≤ N ^ (2 : ℝ) := by
    dsimp [T, localInnerLength]; rw [Nat.cast_pow]
    calc (Q : ℝ) ^ 300 ≤ (N ^ ε) ^ 300 := pow_le_pow_left₀ (by positivity) hQub 300
      _ = N ^ (300 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hN2X : N ^ (2 : ℝ) = X ^ (1 / 500 : ℝ) := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]; unfold rationalAffineTauI; norm_num
  have hQN : (Q : ℝ) ≤ N := hQub.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
      (show ε ≤ 1 by linarith))
  refine ⟨{ configuration := configuration
            shiftC_eq := fun _ => rfl
            shiftD_eq := fun _ => rfl
            point := fun i x t => (m₁ : ℤ) + (i.val : ℤ) + ((L * (x.val + t.val) : ℕ) : ℤ)
            model_eq := ?_
            twist_eq := ?_
            translation := ?_ }, ?_, ?_⟩
  · intro i x t label
    simp only [configuration, data, datum, rationalAffineDatum, dilPowerModel, eval_add, eval_mul,
      eval_C, eval_X, hs, pow_one, ← hAR]
    push_cast
    ring
  · intro i x t
    simp only [configuration, data, datum, rationalAffineDatum, eval_finsetSum, eval_mul,
      eval_C, eval_X, eval_comp, eval_add]
    erw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    push_cast
    ring
  · intro G hG
    have key := dil_translation_avg_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hZ1)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hT1) hXpos G hG (m₁ : ℤ) K
      (fun x t => L * (x.val + t.val)) (L * (Z + T))
      (fun x t => Nat.mul_le_mul_left L (Nat.add_le_add x.isLt.le t.isLt.le))
    have hsrc : (∑ n ∈ Finset.Icc m₁ m₂, G (n : ℤ)) =
        ∑ i ∈ Finset.range K, G ((m₁ : ℤ) + (i : ℤ)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      push_cast
      rfl
    have hfin : (∑ index : Fin K, (data.mass index : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T,
          G ((m₁ : ℤ) + (index.val : ℤ) + ((L * (x.val + t.val) : ℕ) : ℤ))) /
          ((Z : ℂ) * (T : ℂ)))) =
        ∑ i ∈ Finset.range K, ((X⁻¹ : ℝ) : ℂ) *
          ((∑ x : Fin Z, ∑ t : Fin T, G ((m₁ : ℤ) + (i : ℤ) + ((L * (x.val + t.val) : ℕ) : ℤ))) /
            ((Z : ℂ) * (T : ℂ))) :=
      Fin.sum_univ_eq_sum_range (fun i => ((X⁻¹ : ℝ) : ℂ) *
          ((∑ x : Fin Z, ∑ t : Fin T, G ((m₁ : ℤ) + (i : ℤ) + ((L * (x.val + t.val) : ℕ) : ℤ))) /
            ((Z : ℂ) * (T : ℂ)))) K
    change ‖(X : ℂ)⁻¹ * (∑ n ∈ Finset.Icc m₁ m₂, G (n : ℤ)) -
      ∑ index : Fin K, (data.mass index : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T,
          G ((m₁ : ℤ) + (index.val : ℤ) + ((L * (x.val + t.val) : ℕ) : ℤ))) /
          ((Z : ℂ) * (T : ℂ)))‖ ≤ 8 * X ^ (-(1 / 2 : ℝ))
    rw [hsrc, hfin]
    refine key.trans ?_
    have hH : ((L * (Z + T) : ℕ) : ℝ) ≤ 4 * X ^ (1 / 4 + 1 / 500 : ℝ) := by
      push_cast
      rw [Real.rpow_add hXpos]
      have hZT : (Z : ℝ) + (T : ℝ) ≤ 2 * X ^ (1 / 500 : ℝ) := by rw [← hN2X]; linarith
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      calc (L : ℝ) * ((Z : ℝ) + (T : ℝ)) ≤ (2 * X ^ (1 / 4 : ℝ)) * (2 * X ^ (1 / 500 : ℝ)) :=
            mul_le_mul hL_ub hZT (by positivity) (by positivity)
        _ = 4 * (X ^ (1 / 4 : ℝ) * X ^ (1 / 500 : ℝ)) := by ring
    have hexp : X ^ (1 / 4 + 1 / 500 : ℝ) / X ≤ X ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_sub_one hXpos.ne']
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc 2 * ((L * (Z + T) : ℕ) : ℝ) / X ≤ 2 * (4 * X ^ (1 / 4 + 1 / 500 : ℝ)) / X := by gcongr
      _ = 8 * (X ^ (1 / 4 + 1 / 500 : ℝ) / X) := by ring
      _ ≤ 8 * X ^ (-(1 / 2 : ℝ)) := by gcongr
  · -- the selected height lies in the window range
    change grid.retainedHeight ≤ localUpperHeight fixed ε N sel
    refine grid.retainedHeight_le.trans (le_of_lt ?_)
    have hQsel : 2 ≤ localBaseRadix fixed ε N sel := hQa2 sel
    have hup := dil_window_le_upper fixed (by linarith : (1 : ℝ) ≤ N) sel hQsel
    have hlowsel := (hlow sel).2
    have hN11 : (localRadix fixed ε N : ℝ) * N ^ (10 : ℝ) ≤ N ^ fixed.windowLength := by
      have h1 : (localRadix fixed ε N : ℝ) * N ^ (10 : ℝ) ≤ N * N ^ (10 : ℝ) :=
        mul_le_mul_of_nonneg_right hQN (by positivity)
      have h2 : N * N ^ (10 : ℝ) = N ^ (11 : ℝ) := by
        rw [show (11 : ℝ) = 1 + 10 by norm_num, Real.rpow_add hNpos, Real.rpow_one]
      have h3 : N ^ (11 : ℝ) ≤ N ^ fixed.windowLength :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          change (11 : ℝ) ≤ windowLen; linarith)
      calc (localRadix fixed ε N : ℝ) * N ^ (10 : ℝ) ≤ N * N ^ (10 : ℝ) := h1
        _ = N ^ (11 : ℝ) := h2
        _ ≤ N ^ fixed.windowLength := h3
    have hlt' : ((localBaseRadix fixed ε N sel : ℝ)) ^ grid.lowerHeight sel <
        (localBaseRadix fixed ε N sel : ℝ) ^ localUpperHeight fixed ε N sel := by linarith
    have hQsel' : (1 : ℝ) < localBaseRadix fixed ε N sel := by exact_mod_cast hQsel
    exact (pow_lt_pow_iff_right₀ hQsel').mp hlt'
  · -- the full ranges dominate the readouts
    have hpA : (0 : ℝ) ≤ (p : ℝ) * (A : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hApos.le)
    have hXN : X ^ (B₀ + 2) ≤ N ^ fixed.windowLength := by
      rw [hNdef, ← Real.rpow_mul hXpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      change B₀ + 2 ≤ rationalAffineTauI * windowLen
      unfold rationalAffineTauI
      dsimp only [windowLen]
      linarith
    have hgen : ∀ m : ℕ, m ≤ p → ∀ (label : LocalLabel shape), ∀ n ∈ Finset.Icc m₁ m₂,
        ((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n + ((P.coeff 0 : ℝ) +
          ((b label.2.1 : ℤ) : ℝ)) <
          (localBaseRadix fixed ε N label.2.1 : ℝ) ^ localUpperHeight fixed ε N label.2.1 := by
      intro m hm label n hn
      have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hm₂
      have hu : ((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n ≤ ((p : ℝ) * (A : ℝ)) * X := by
        unfold dilPowerModel
        rw [hs, pow_one, pow_one, ← hAR]
        push_cast
        exact dil_affine_term_le (by exact_mod_cast hm) hnX (Nat.cast_nonneg _)
          (by exact_mod_cast hApos.le) (Nat.cast_nonneg _)
      have h := dil_lin_bound hX1 hB₀ hpA hu (hb label.2.1) hXlin
      have hup := dil_window_le_upper fixed (by linarith : (1 : ℝ) ≤ N) label.2.1
        (hQa2 label.2.1)
      exact h.trans_le (hXN.trans hup)
    intro label n hn
    exact ⟨hgen p le_rfl label n hn, hgen p' hlt.le label n hn⟩

end GelfondSarnak.AutomaticOrbits
