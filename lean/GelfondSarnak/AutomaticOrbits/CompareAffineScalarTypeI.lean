import GelfondSarnak.AutomaticOrbits.CompareAffineScalar
import GelfondSarnak.AutomaticOrbits.CompareAffineTypeI

/-!
# The scalar clause for affine inputs: setup and Type I

Paper, `b:z1-comparison`: "A single active scalar digit character in one base has the same bound
without subtraction." For one base `q`, one position and the shift `b` in the constant term,
§`b:affine-models` applies verbatim; the local window theorem with the digit weight `w` in the one
label of each group bounds the translated means by `Q^{-c Γ_q(w)}`.

* `cmpScalarStar`: the one base of the scalar data;
* `cmp_scalar_setup`: the constants of §`b:affine-models` for the scalar data and the local
  estimate of the rescaled template;
* `cmp_scalar_threshold`: the inputs `P(m n) + b` are negative below `⌈-(β₀ + b)/(α m)⌉` and
  nonnegative from there on;
* `cmp_scalar_affine_typeI_sums`: the Type-I sums, uniformly in `|b| ≤ X^{B₀}` and `deg Q ≤ k`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter PisotNumeration Automata Arithmetic

/-- The one base of the scalar data. -/
def cmpScalarStar (q : ℕ) (hq : 2 ≤ q) (k groups : ℕ) (hgroups : groups = 1 ∨ groups = 2) :
    Fin (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups).baseCount :=
  ⟨0, by simp [globalLocalShape, cmpScalarData]⟩

/-- Paper: §`b:affine-models` for one base. The fixed constants and, for all large `N`, the
paper's grid, the union bound of the test failures and the local window estimate of the
rescaled template at `N^{1/λ}`. -/
theorem cmp_scalar_setup (q : ℕ) (hq : 2 ≤ q) (k groups : ℕ) (hgroups : groups = 1 ∨ groups = 2)
    {w : ℝ} (hw : 11 < w) {As : ℤ} (hA : 0 < As) {Bs : ℕ} (hB : 1 ≤ Bs) :
    ∃ (ε₀ lam : ℝ) (hlam : 1 ≤ lam) (cLoc CLoc : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 150 ∧
      lam * ε₀ = cmpAffineEps ∧ 0 < cLoc ∧ 0 < CLoc ∧
      ∀ᶠ N : ℝ in atTop, (1 ≤ N ∧
        ∃ grid : LocalGrid (rationalAffineLocalFixed
          (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)
          (cmpScalarStar q hq k groups hgroups) w hw) ε₀ N,
          (localRadix (rationalAffineLocalFixed
            (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)
            (cmpScalarStar q hq k groups hgroups) w hw) ε₀ N : ℝ) ≤ N ^ ε₀ ∧
          N ^ (ε₀ / 2) ≤ (localRadix (rationalAffineLocalFixed
            (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)
            (cmpScalarStar q hq k groups hgroups) w hw) ε₀ N : ℝ) ∧
          (∀ a, 2 ≤ localBaseRadix (rationalAffineLocalFixed
            (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)
            (cmpScalarStar q hq k groups hgroups) w hw) ε₀ N a) ∧
          ∀ (mFixed : ℕ), 1 ≤ mFixed → (mFixed : ℝ) ≤ N ^ (1 / 10 : ℝ) →
          ∀ (mConst : Fin (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl
              hgroups).groups → ℕ) (M W : ℕ), 1 ≤ W → N ^ (100 : ℝ) ≤ (W : ℝ) →
            (((Finset.Ico M (M + W)).filter (fun v =>
              rationalAffineBadParam (cmpScalarStar q hq k groups hgroups) w hw grid As Bs
                mFixed mConst v)).card : ℝ) / (W : ℝ) ≤
              ((localRadix (rationalAffineLocalFixed
                (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)
                (cmpScalarStar q hq k groups hgroups) w hw) ε₀ N : ℝ))⁻¹) ∧
        LocalEstimateAt (cmpAffineFixed
            (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)
            (cmpScalarStar q hq k groups hgroups) w hw lam hlam)
          (localEpsilon (cmpAffineFixed
            (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)
            (cmpScalarStar q hq k groups hgroups) w hw lam hlam)) cLoc CLoc (N ^ lam⁻¹) := by
  let shape := globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups
  have hindep : ∀ a b : Fin shape.baseCount, a ≠ b →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base b) := by
    intro a b hab
    exact absurd (Fin.ext (by
      have h1 := a.isLt
      have h2 := b.isLt
      change a.val < 1 at h1
      change b.val < 1 at h2
      omega)) hab
  obtain ⟨ε₀, lam, hlam, hε₀, hε₀small, hlamEq, hev⟩ :=
    cmp_affine_setup (shape := shape) (cmpScalarStar q hq k groups hgroups) hindep hw hA hB
  have hs : shape.degree = 1 := rfl
  let fixed₁ := cmpAffineFixed shape (cmpScalarStar q hq k groups hgroups) w hw lam hlam
  obtain ⟨cLoc, CLoc, N₀, _, hcLoc, hCLoc, _, hLocal⟩ :=
    affine_local_at_smaller_epsilon fixed₁ hs (localEpsilon_pos fixed₁) le_rfl
  refine ⟨ε₀, lam, hlam, cLoc, CLoc, hε₀, hε₀small, hlamEq, hcLoc, hCLoc, ?_⟩
  have hlaminv : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  filter_upwards [hev, (tendsto_rpow_atTop hlaminv).eventually (eventually_ge_atTop (N₀ : ℝ))]
    with N hN hN₀
  exact ⟨hN, (hLocal _ hN₀).2⟩

/-- The sign threshold of the affine inputs `P(m n) + b`. -/
theorem cmp_scalar_threshold {P : Polynomial ℚ} (hP : IntegerValued P) (hdeg : P.natDegree = 1)
    (hlc : 0 < P.leadingCoeff) (b : ℤ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (n < ⌈-((P.coeff 0 : ℝ) + (b : ℝ)) / ((P.leadingCoeff : ℝ) * (m : ℝ))⌉₊ →
        intEval P (m * n) + b < 0) ∧
      (⌈-((P.coeff 0 : ℝ) + (b : ℝ)) / ((P.leadingCoeff : ℝ) * (m : ℝ))⌉₊ ≤ n →
        0 ≤ intEval P (m * n) + b) := by
  have halpha : (0 : ℝ) < (P.leadingCoeff : ℝ) := Rat.cast_pos.mpr hlc
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : 0 < (P.leadingCoeff : ℝ) * (m : ℝ) := mul_pos halpha hmR
  have hval : ((intEval P (m * n) + b : ℤ) : ℝ) =
      (P.leadingCoeff : ℝ) * (m : ℝ) * (n : ℝ) + ((P.coeff 0 : ℝ) + (b : ℝ)) := by
    have h := cmp_eval_map_natCast hP (m * n)
    rw [cmp_affine_eval P hdeg] at h
    push_cast at h ⊢
    linear_combination -h
  constructor
  · intro hn
    have h := (Nat.lt_ceil).mp hn
    rw [lt_div_iff₀ hden] at h
    have : ((intEval P (m * n) + b : ℤ) : ℝ) < 0 := by rw [hval]; nlinarith
    exact_mod_cast this
  · intro hn
    have h := (Nat.ceil_le).mp hn
    rw [div_le_iff₀ hden] at h
    have : (0 : ℝ) ≤ ((intEval P (m * n) + b : ℤ) : ℝ) := by rw [hval]; nlinarith
    exact_mod_cast this

set_option maxHeartbeats 1600000 in
/-- Paper: `b:z1-comparison`, scalar clause, §`b:affine-models`, Type I. The Type-I sums of the
scalar sequence along affine inputs, uniformly in the shift `|b| ≤ X^{B₀}` and the twist of degree
at most `k`: a main term with the carry-defect saving and a fixed power error term. -/
theorem cmp_scalar_affine_typeI_sums (q : ℕ) (hq : 2 ≤ q) (wt : ℕ → ℝ) (hw0 : wt 0 = 0)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hdeg : P.natDegree = 1)
    (hlc : 0 < P.leadingCoeff) (B₀ : ℝ) (hB₀ : 0 < B₀) (k : ℕ) :
    ∃ c₁ Cm X₀ : ℝ, 0 < c₁ ∧ 0 ≤ Cm ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ → ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
      ∀ (interval : SummationInterval X) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (X ^ cmpAffineC) ^ 2 →
        ‖typeISum (cmpScalarSeq q wt P b Q) interval m‖ ≤
          Cm * (X / (m : ℝ)) * X ^ (-c₁ * carryDefect q wt) +
            8 * (X / (m : ℝ)) * X ^ (-(1 / 2 : ℝ)) := by
  let data := cmpScalarData q hq k
  let shape := globalLocalShape data 1 1 le_rfl (Or.inl rfl)
  have hs : shape.degree = 1 := rfl
  have hpositions : ∀ a, shape.positionCount a = 1 := fun _ => rfl
  let star := cmpScalarStar q hq k 1 (Or.inl rfl)
  let w := cmpAffineWindow B₀
  have hw : 11 < w := cmpAffineWindow_gt hB₀.le
  have hA : 0 < P.leadingCoeff.num := Rat.num_pos.mpr hlc
  have hB : 1 ≤ P.leadingCoeff.den := P.leadingCoeff.den_pos
  obtain ⟨ε₀, lam, hlam, cLoc, CLoc, hε₀, hε₀small, hlamEq, hcLoc, hCLoc, hev⟩ :=
    cmp_scalar_setup q hq k 1 (Or.inl rfl) hw hA hB
  let fixed₁ := cmpAffineFixed shape star w hw lam hlam
  let alpha : ℝ := (P.leadingCoeff : ℝ)
  have halpha : 0 < alpha := Rat.cast_pos.mpr hlc
  have halphaEq : alpha = (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) := Rat.cast_def _
  let β₀ : ℝ := (P.coeff 0 : ℝ)
  let τ : ℝ := 1 / 1000
  have hτ : 0 < τ := by norm_num
  have hlampos : 0 < lam := by linarith
  let K : ℝ := 2 * (2 * alpha) + |β₀| + 2
  let c₁ : ℝ := τ * ε₀ / 2 * cLoc
  have hc₁ : 0 < c₁ := by positivity
  have hN_tend : Tendsto (fun X : ℝ => X ^ τ) atTop atTop := tendsto_rpow_atTop hτ
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((hN_tend.eventually hev).and
    ((eventually_ge_atTop (16 : ℝ)).and ((eventually_ge_atTop K).and
      (((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 20 by norm_num)).eventually
        (eventually_ge_atTop 2)).and
        (((tendsto_rpow_atTop (show 0 < τ * lam⁻¹ by positivity)).eventually
          (eventually_ge_atTop 2)).and
          ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually
            (eventually_ge_atTop 4)))))))
  refine ⟨c₁, CLoc, X₀, hc₁, hCLoc.le, ?_⟩
  intro X hX b hb Q hQ interval m hm hmc
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = X ^ τ := ⟨_, rfl⟩
  have hXX := hX₀ X hX
  beta_reduce at hXX
  rw [← hNdef] at hXX
  obtain ⟨⟨⟨hN1, grid, hQub, hQlb, hQa2, hbadProp⟩, hLocal⟩, hX16, hXK, hX320, hXscale, hX12⟩ :=
    hXX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hN0 : 0 < N := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmX : (m : ℝ) ≤ X ^ (2 * cmpAffineC) := by
    rw [mul_comm, Real.rpow_mul hXpos.le]
    simpa only [Real.rpow_two] using hmc
  have hm_r : (m : ℝ) ≤ N ^ (1 / 10 : ℝ) := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
    exact hmX.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [cmpAffineC, τ]))
  -- the dilation parameter
  let W : ℕ := Nat.floor (X ^ (1 / 4 : ℝ))
  have hX14 : 2 ≤ X ^ (1 / 4 : ℝ) := hX320.trans
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hW_lb : X ^ (1 / 4 : ℝ) / 2 ≤ (W : ℝ) := by
    have := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))
    linarith
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ W := by linarith
    exact_mod_cast this
  have hWlb : N ^ (100 : ℝ) ≤ (W : ℝ) := by
    calc N ^ (100 : ℝ) = X ^ (1 / 10 : ℝ) := by
          rw [hNdef, ← Real.rpow_mul hXpos.le]
          norm_num [τ]
      _ = X ^ (1 / 10 : ℝ) * 2 / 2 := by ring
      _ ≤ X ^ (1 / 10 : ℝ) * X ^ (3 / 20 : ℝ) / 2 := by gcongr
      _ = X ^ (1 / 4 : ℝ) / 2 := by
          rw [← Real.rpow_add hXpos]
          norm_num
      _ ≤ (W : ℝ) := hW_lb
  have hprop := hbadProp m hm hm_r (fun _ => 1) W W hW1 hWlb
  set Qr : ℕ := localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N
  have hQ2 : 2 ≤ Qr := by
    have h := hQa2 (rationalAffineLocalFixed shape star w hw).reference.2.1
    rwa [Drawing.localBaseRadix_reference] at h
  have hQ_inv_lt1 : ((Qr : ℝ))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < Qr by omega))
  have hexL : ∃ Ld ∈ Finset.Ico W (W + W),
      ¬ rationalAffineBadParam (shape := shape) star w hw grid P.leadingCoeff.num
        P.leadingCoeff.den m (fun _ => 1) Ld := by
    by_contra hnone
    push Not at hnone
    have hfull : (Finset.Ico W (W + W)).filter (fun v =>
        rationalAffineBadParam (shape := shape) star w hw grid P.leadingCoeff.num
          P.leadingCoeff.den m (fun _ => 1) v) = Finset.Ico W (W + W) :=
      Finset.filter_eq_self.mpr hnone
    rw [hfull, Nat.card_Ico, show W + W - W = W by omega,
      div_self (by exact_mod_cast (show W ≠ 0 by omega))] at hprop
    linarith
  obtain ⟨Ld, hLdmem, hLdgood⟩ := hexL
  have hLd1 : 1 ≤ Ld := by have := (Finset.mem_Ico.mp hLdmem).1; omega
  have hLd_ub : (Ld : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
    have hLt : Ld < W + W := (Finset.mem_Ico.mp hLdmem).2
    have hLt' : (Ld : ℝ) < ((W + W : ℕ) : ℝ) := Nat.cast_lt.mpr hLt
    push_cast at hLt'
    have : (W : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    linarith
  -- the canonical interval and its upper part
  set Y : ℝ := X / (m : ℝ) with hYdef
  have hY : 0 < Y := div_pos hXpos hmR
  obtain ⟨hcanon, hcanonRange⟩ := typeISum_eq_canonical_Ico (cmpScalarSeq q wt P b Q) interval m hm
  set A := naturalIntervalStart (typeIProductInterval interval m hm).indices
  set L := (typeIProductInterval interval m hm).indices.card
  let G : ℕ → ℂ := fun n => cmpScalarSeq q wt P b Q (m * n)
  have hG : ∀ n, ‖G n‖ ≤ 1 := fun n => cmp_norm_scalarSeq_le q wt P b Q _
  set T₀ : ℕ := ⌈-(β₀ + (b : ℝ)) / (alpha * (m : ℝ))⌉₊
  have hthr := cmp_scalar_threshold hPint hdeg hlc b hm
  have hzero : ∀ n < T₀, G n = 0 := by
    intro n hn
    have h := (hthr n).1 hn
    simp only [G, cmpScalarSeq, digitCharZ, ite_eq_right_iff.mpr (fun h' => absurd h' (not_le.mpr h)),
      zero_mul]
  have hsumEq : ∑ n ∈ Finset.Ico A (A + L), cmpScalarSeq q wt P b Q (m * n) =
      ∑ n ∈ Finset.range L, G (A + n) := by
    rw [Finset.sum_Ico_eq_sum_range, show A + L - A = L by omega]
  have hupper := cmp_sum_upper_part G A L T₀ hzero
  set A' := max A T₀
  set L' := A + L - A'
  have hL' : (L' : ℝ) ≤ 6 * Y := by
    have hLL : L' ≤ L := by omega
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · have : L' = 0 := by omega
      rw [this, Nat.cast_zero]
      positivity
    · have h0 := (hcanonRange A (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).1
      have h1 := (hcanonRange (A + L - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
      have hcast : ((A + L - 1 : ℕ) : ℝ) = (A : ℝ) + (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast] at h1
      have : (L' : ℝ) ≤ L := by exact_mod_cast hLL
      have hY1 : 1 ≤ Y := by
        rw [hYdef, le_div_iff₀ hmR, one_mul]
        exact hmX.trans (by
          calc X ^ (2 * cmpAffineC) ≤ X ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [cmpAffineC])
            _ = X := Real.rpow_one X)
      linarith
  -- scale, lengths and the translation error
  have hNscale : N ^ lam⁻¹ = X ^ (τ * lam⁻¹) := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
  obtain ⟨hZ, hT⟩ := cmp_affine_lengths_le hs star hw hlam hlamEq hN1 hε₀small hQub
  have hN2 : N ^ 2 = X ^ (1 / 500 : ℝ) := by
    rw [hNdef, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num [τ]
  have hm' : (m : ℝ) ≤ X ^ (1 / 50000 : ℝ) := by
    have : X ^ (2 * cmpAffineC) = X ^ (1 / 50000 : ℝ) := by norm_num [cmpAffineC]
    rw [← this]
    exact hmX
  have hH : ((Ld * (localOuterLength (N ^ lam⁻¹) +
      localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) ≤
      4 * X ^ ((1 / 4 : ℝ) + 1 / 500) := by
    push_cast
    have hsum : (localOuterLength (N ^ lam⁻¹) : ℝ) +
        (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ) ≤
        2 * X ^ (1 / 500 : ℝ) := by
      rw [← hN2]
      linarith
    calc (Ld : ℝ) * ((localOuterLength (N ^ lam⁻¹) : ℝ) +
          (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ))
        ≤ (2 * X ^ (1 / 4 : ℝ)) * (2 * X ^ (1 / 500 : ℝ)) := by gcongr
      _ = 4 * X ^ ((1 / 4 : ℝ) + 1 / 500) := by rw [Real.rpow_add hXpos]; ring
  have hmH : (m : ℝ) * ((Ld * (localOuterLength (N ^ lam⁻¹) +
      localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) ≤ X := by
    calc (m : ℝ) * ((Ld * (localOuterLength (N ^ lam⁻¹) +
          localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ)
        ≤ X ^ (1 / 50000 : ℝ) * (4 * X ^ ((1 / 4 : ℝ) + 1 / 500)) := by gcongr
      _ = 4 * X ^ ((1 / 50000 : ℝ) + ((1 / 4 : ℝ) + 1 / 500)) := by
          rw [Real.rpow_add hXpos (1 / 50000 : ℝ)]
          ring
      _ ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
          apply mul_le_mul hX12 (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
            (by positivity) (by positivity)
      _ = X := by rw [← Real.rpow_add hXpos]; norm_num
  have herror : 2 * ((Ld * (localOuterLength (N ^ lam⁻¹) +
      localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) / Y ≤
      8 * X ^ (-(1 / 2 : ℝ)) := by
    calc 2 * ((Ld * (localOuterLength (N ^ lam⁻¹) +
          localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) / Y
        = 2 * ((Ld * (localOuterLength (N ^ lam⁻¹) +
          localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) * (m : ℝ) / X := by
          rw [hYdef]
          field_simp
      _ ≤ 2 * (4 * X ^ ((1 / 4 : ℝ) + 1 / 500)) * X ^ (1 / 50000 : ℝ) / X := by gcongr
      _ = 8 * (X ^ ((1 / 4 : ℝ) + 1 / 500) * X ^ (1 / 50000 : ℝ) / X) := by ring
      _ = 8 * X ^ ((1 / 4 : ℝ) + 1 / 500 + 1 / 50000 - 1) := by
          rw [← Real.rpow_add hXpos, Real.rpow_sub_one hXpos.ne']
      _ ≤ 8 * X ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
            (by norm_num)
  -- the window identity on the upper part
  have hQa : ∀ a, 2 ≤ localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a := by
    intro a
    rw [cmp_affine_baseRadix_eq hs star hw hlam hlamEq hN0 a]
    exact hQa2 a
  have hNw : X ^ (B₀ + 2) ≤ N ^ w := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by
      simp only [τ, w, cmpAffineWindow]
      nlinarith)
  let twistAt : ℕ → Polynomial ℝ := fun n =>
    Q.comp (C (((m * Ld : ℕ) : ℝ)) * Polynomial.X + C (((m * n : ℕ) : ℝ)))
  have htwistDeg : ∀ n, (twistAt n).natDegree ≤ shape.twistDegree := by
    intro n
    have hlin : (C (((m * Ld : ℕ) : ℝ)) * Polynomial.X + C (((m * n : ℕ) : ℝ))).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        (by rw [natDegree_C]; omega))
    refine natDegree_comp_le.trans ((Nat.mul_le_mul hQ hlin).trans ?_)
    change k * 1 ≤ max k 1
    omega
  have hwindow : ∀ n x t : ℕ, A' ≤ n → n < A' + L' →
      x < localOuterLength (N ^ lam⁻¹) →
      t < localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) →
      G (n + Ld * (x + t)) =
        e ((twistAt n).eval ((x : ℝ) + ((1 : ℕ) : ℝ) * (t : ℝ))) *
          localWindowProduct fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) (fun _ _ => wt)
            (cmpAffineDatum shape hs alpha halpha (fun _ => m) (fun _ => hm) (n : ℝ) Ld hLd1
              (fun _ => β₀ + (b : ℝ)) (twistAt n) (htwistDeg n)) x t := by
    intro n x t hn1 hn2 hx ht
    have hnT : T₀ ≤ n + Ld * (x + t) := le_trans (le_max_right A T₀) (hn1.trans (by omega))
    have hnn : 0 ≤ intEval P (m * (n + Ld * (x + t))) + b := (hthr _).2 hnT
    have hup : ∀ a, intEval P (m * (n + Ld * (x + t))) + b <
        (localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) ^
          localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a := by
      intro a
      have hrange := cmp_affine_upper_range hs star hw hlam hlamEq hN1 hQa2 a
      have hval : ((intEval P (m * (n + Ld * (x + t))) + b : ℤ) : ℝ) < N ^ w := by
        have h := cmp_eval_map_natCast hPint (m * (n + Ld * (x + t)))
        rw [cmp_affine_eval P hdeg] at h
        have hnR : (n : ℝ) < 2 * Y := by
          have := (hcanonRange n (Finset.mem_Ico.mpr ⟨le_trans (le_max_left A T₀) hn1,
            by omega⟩)).2
          exact this
        have hsR : ((Ld * (x + t) : ℕ) : ℝ) ≤ ((Ld * (localOuterLength (N ^ lam⁻¹) +
            localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left Ld (Nat.add_le_add hx.le ht.le)
        have h1 : (m : ℝ) * (n : ℝ) ≤ 2 * X := by
          have := mul_le_mul_of_nonneg_left hnR.le hmR.le
          rw [hYdef, show (m : ℝ) * (2 * (X / (m : ℝ))) = 2 * X by field_simp] at this
          exact this
        have h2 : (m : ℝ) * ((Ld * (x + t) : ℕ) : ℝ) ≤ X :=
          (mul_le_mul_of_nonneg_left hsR hmR.le).trans hmH
        have hsplitR : (((m * (n + Ld * (x + t)) : ℕ) : ℝ)) =
            (m : ℝ) * (n : ℝ) + (m : ℝ) * ((Ld * (x + t) : ℕ) : ℝ) := by
          push_cast
          ring
        have hpt : (((m * (n + Ld * (x + t)) : ℕ) : ℝ)) ≤ 3 * X := by
          rw [hsplitR]
          linarith
        have hb' : (b : ℝ) ≤ X ^ B₀ := (le_abs_self _).trans hb
        have hβ : β₀ ≤ |β₀| := le_abs_self _
        have hlt := cmp_affine_input_lt hX1 (by positivity : 0 < 2 * alpha) hB₀.le hXK
        have hαX : 0 < alpha * X := mul_pos halpha hXpos
        have h3 : alpha * (((m * (n + Ld * (x + t)) : ℕ) : ℝ)) ≤ 2 * (2 * alpha) * X := by
          calc alpha * (((m * (n + Ld * (x + t)) : ℕ) : ℝ)) ≤ alpha * (3 * X) :=
                mul_le_mul_of_nonneg_left hpt halpha.le
            _ = 3 * (alpha * X) := by ring
            _ ≤ 4 * (alpha * X) := by linarith
            _ = 2 * (2 * alpha) * X := by ring
        have hval' : ((intEval P (m * (n + Ld * (x + t))) : ℤ) : ℝ) =
            alpha * (((m * (n + Ld * (x + t)) : ℕ) : ℝ)) + β₀ := h.symm
        rw [Int.cast_add, hval']
        linarith
      have hcast : (((localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) ^
            localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) : ℝ) =
          (localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℝ) ^
            localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a := by
        rw [Int.cast_pow, Int.cast_natCast]
      have hfin : ((intEval P (m * (n + Ld * (x + t))) + b : ℤ) : ℝ) <
          (((localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) ^
            localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) : ℝ) := by
        rw [hcast]
        exact hval.trans_le hrange
      exact_mod_cast hfin
    have hwin := cmp_scalar_window_eq q hq k 1 (Or.inl rfl) hPint hdeg halpha b Q wt hw0 hQa
      (fun _ => m) (fun _ => hm) Ld hLd1 n x t (twistAt n) (htwistDeg n)
      (by
        simp only [twistAt, eval_comp, eval_add, eval_mul, eval_C, eval_X, Fin.sum_univ_one,
          Fin.val_zero, pow_zero, one_mul]
        congr 1
        push_cast
        ring)
      (fun _ => hnn) (fun _ a => hup a)
    have hG' : G (n + Ld * (x + t)) = ∏ g : Fin 1,
        conjugatePow g.val (cmpScalarSeq q wt P b Q (m * (n + Ld * (x + t)))) := by
      simp only [Fin.prod_univ_one, conjugatePow, G]
    exact hG'.trans hwin.symm
  have hlead : ∀ g : Fin shape.groups, alpha * (((fun _ => m) g : ℕ) : ℝ) * (Ld : ℝ) =
      (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) *
        (if g = (rationalAffineLocalFixed shape star w hw).reference.1 then
          ((m : ℝ) * (Ld : ℝ)) else (((fun _ => 1) g : ℕ) : ℝ)) := by
    intro g
    rw [ite_eq_left (Subsingleton.elim (α := Fin 1) _ _), ← halphaEq]
    ring
  have hbound := cmp_affine_scalar_bound hs hpositions star hw hlam hlamEq hN1 grid hLdgood alpha
    halpha (fun _ => m) (fun _ => hm) Ld hLd1 hlead (fun _ => β₀ + (b : ℝ)) twistAt htwistDeg
    (fun _ _ => wt) (fun _ _ => hw0) hLocal G hG A' L' hY hL' hwindow
  -- the radix bound `Q^{-cΓ} ≤ X^{-c₁Γ}`
  have hΓ0 : 0 ≤ carryDefect q wt := carryDefect_nonneg q wt
  have hQlbX : X ^ (τ * ε₀ / 2) ≤ (localRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ) := by
    rw [cmp_affine_radix_eq hs star hw hlam hlamEq hN0]
    calc X ^ (τ * ε₀ / 2) = N ^ (ε₀ / 2) := by
          rw [hNdef, ← Real.rpow_mul hXpos.le]
          ring_nf
      _ ≤ _ := hQlb
  have hQpow : Real.rpow (localRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ)
      (-cLoc * carryDefect q wt) ≤ X ^ (-c₁ * carryDefect q wt) := by
    calc Real.rpow (localRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ)
          (-cLoc * carryDefect q wt)
        ≤ (X ^ (τ * ε₀ / 2)) ^ (-cLoc * carryDefect q wt) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hQlbX
            (by nlinarith [hcLoc.le])
      _ = X ^ (-c₁ * carryDefect q wt) := by
          rw [← Real.rpow_mul hXpos.le]
          congr 1
          simp only [c₁]
          ring
  -- assembling
  rw [hcanon, hsumEq, hupper]
  have hYC : ((Y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hnorm : ‖∑ n ∈ Finset.range L', G (A' + n)‖ =
      Y * ‖((Y : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L', G (A' + n)‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
    field_simp
  rw [hnorm]
  calc Y * ‖((Y : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L', G (A' + n)‖
      ≤ Y * (8 * X ^ (-(1 / 2 : ℝ)) + CLoc * X ^ (-c₁ * carryDefect q wt)) := by
        apply mul_le_mul_of_nonneg_left _ hY.le
        refine hbound.trans (add_le_add herror ?_)
        exact mul_le_mul_of_nonneg_left hQpow hCLoc.le
    _ = CLoc * Y * X ^ (-c₁ * carryDefect q wt) + 8 * Y * X ^ (-(1 / 2 : ℝ)) := by ring

end GelfondSarnak.AutomaticOrbits
