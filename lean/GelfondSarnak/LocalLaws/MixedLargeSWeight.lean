import GelfondSarnak.LocalLaws.MixedStatements
import GelfondSarnak.PisotNumeration.CSampReserved
import GelfondSarnak.PisotNumeration.CNegCharA

/-!
# The mixed weight and its mean

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, paragraph "The mixed weight
and its mean", eq. `cllt:jointweight`: `mixedWeightMean_holds : MixedWeightMeanStatement`.

"To verify it, expand all tents through frequencies `⌊N^{100K}⌋`; the tent coefficients have
absolute sum bounded by the reciprocal radius. Their absolute Fourier sums multiply to at most
`N^K`, and the omitted tail costs `O_s(N^{K+100s(s+5)−100K})`. At the highest nonempty degree
`k` in `u` containing row terms, the nonzero integer vector has coefficients bounded by
`2N^{100K}(B_0D_0)^s + 2N^{4+2r}`. … For `k = 1` we may first multiply by `M_b ≤ N^{s+2}` in
case Q, so the leading distance is at least `N^{−K⁴−s−2}`. If only `β` occurs and it is
nonintegral the distance is at least `1/M_b`. The estimate (`a:weyl`), or the geometric sum
bounds each nonconstant mean by `O(N^{−200K})` because `U ≥ N^{K^{11}}`."

The proof is the one of `PisotNumeration.csamp_reserved_row_law` (file `PisotNumeration/CSampReserved.lean`),
copied and adapted: the tent coordinates `(R, k)` carry the multiplier `D'^k` (`D' = B₀D₀`, the
step `d = D'u`), the radii are `N^{−100(s+5) j_R}`, and the linear twist contains the rational
shift `β` with `β M_b ∈ ℤ`. The lemmas `RowCoordinates.weight_mean_one` and
`RowCoordinates.weight_twisted_mean` (tent Fourier expansion, highest occupied power of `u`,
Weyl differencing) do the analysis; only the numerical budget is new.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Transfer GelfondSarnak.Parameters Filter

/-! ## The numerical facts for `K = 10^8 (s+r+1)^6 4^s` -/

/-- The basic size facts of `K = mixedK r s`. -/
theorem mixedw_K_basic {r s : ℕ} (hs : 1 ≤ s) :
    let T : ℝ := (s : ℝ) + r + 1
    let Kr : ℝ := (mixedK r s : ℝ)
    1200 * T ^ 5 * 1000 ≤ Kr ∧ 151 * (4 : ℝ) ^ s * T ^ 2 * 1000 ≤ Kr ∧ (1000 : ℝ) ≤ Kr ∧
      (2 : ℝ) ≤ T ∧ (s : ℝ) ≤ T ∧ (r : ℝ) ≤ T ∧ (1 : ℝ) ≤ s ∧ (2 : ℝ) ^ s ≤ (4 : ℝ) ^ s ∧
      (1 : ℝ) ≤ (2 : ℝ) ^ s := by
  intro T Kr
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hT2 : (2 : ℝ) ≤ T := by simp only [T]; linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ s := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have h24 : (2 : ℝ) ^ s ≤ (4 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
  have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hK : Kr = 10 ^ 8 * T ^ 6 * (4 : ℝ) ^ s := by
    simp only [Kr, T, mixedK]; push_cast; ring
  have hT5 : T ^ 5 ≤ T ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT25 : T ^ 2 ≤ T ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT0 : 1 ≤ T ^ 6 := one_le_pow₀ hT1
  have hT50 : 0 ≤ T ^ 5 := by positivity
  refine ⟨?_, ?_, ?_, hT2, by simp only [T]; linarith, by simp only [T]; linarith, hs1, h24, h21⟩
  · rw [hK]; nlinarith
  · rw [hK]
    have : (0 : ℝ) ≤ (4 : ℝ) ^ s := by positivity
    nlinarith
  · rw [hK]; nlinarith

/-- The real exponent inequalities of the budget (copy of `PisotNumeration.csamp_res_exp_facts` with the
radius exponent `A = 100(s+5)`, the multiplier bound `D'^s ≤ N^{s(2r+s+3)}` and the linear gap
`N^{−K⁴−s−2}`). -/
theorem mixedw_exp_facts {r s : ℕ} (hs : 1 ≤ s) (Kr E Ew : ℝ) (hKr : Kr = (mixedK r s : ℝ))
    (hE : E = 40 * Kr * 2 ^ s)
    (hEw : Ew = (100 * ((s : ℝ) + 5)) * s * ((s * (2 * (s + 1) ^ 2) : ℕ) : ℝ)) :
    -E < -(15 * Kr * 2 ^ s) ∧ E - Kr ^ 11 < -(15 * Kr * 2 ^ s) ∧
      Kr ^ 4 - Kr ^ 11 < -(15 * Kr * 2 ^ s) ∧
      Kr ^ 4 + ((s : ℝ) + 2) - Kr ^ 11 < -(30 * Kr) ∧
      Ew - 30 * Kr < -(20 * Kr) ∧ Ew + (100 * ((s : ℝ) + 5)) * s - 100 * Kr < -(20 * Kr) ∧
      1 + E * ((s : ℝ) - 1) + (100 * Kr + (s : ℝ) * (2 * r + s + 3)) < Kr ^ 2 ∧
      100 * Kr + (s : ℝ) * (2 * r + s + 3) ≤ Kr ^ 2 ∧
      ((s : ℝ) + 2) + 100 * Kr + (2 * r + s + 3) ≤ Kr ^ 2 ∧
      ((s : ℝ) + 2) + (4 + 2 * r) ≤ Kr ^ 2 ∧ 0 < E ∧ 0 < Kr := by
  obtain ⟨b1, b2, b3, hT2, hsT, hrT, hs1, h24, h21⟩ := mixedw_K_basic (r := r) hs
  set T : ℝ := (s : ℝ) + r + 1 with hT
  rw [← hKr] at b1 b2 b3
  subst hE hEw
  have hK1 : (1 : ℝ) ≤ Kr := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hEw' : (100 * ((s : ℝ) + 5)) * s * ((s * (2 * (s + 1) ^ 2) : ℕ) : ℝ) ≤ Kr / 1000 := by
    push_cast
    have h1 : (s : ℝ) + 5 ≤ 6 * T := by linarith
    have h2 : (s : ℝ) + 1 ≤ T := by linarith
    have hs0 : (0 : ℝ) ≤ s := by linarith
    have h3 : (100 * ((s : ℝ) + 5)) * s * (s * (2 * ((s : ℝ) + 1) ^ 2)) ≤
        (100 * (6 * T)) * T * (T * (2 * T ^ 2)) := by
      have hsq : ((s : ℝ) + 1) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      gcongr
    have : (100 * (6 * T)) * T * (T * (2 * T ^ 2)) = 1200 * T ^ 5 := by ring
    linarith
  have hAs : (100 * ((s : ℝ) + 5)) * s ≤ Kr / 1000 := by
    have h1 : (s : ℝ) + 5 ≤ 6 * T := by linarith
    have : (100 * ((s : ℝ) + 5)) * s ≤ 600 * T ^ 2 := by nlinarith
    have hT5 : T ^ 2 ≤ T ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
    nlinarith
  have h4s : (4 : ℝ) ≤ (4 : ℝ) ^ s := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hsmall : 40 * (2 : ℝ) ^ s * s + 101 + (s : ℝ) * (2 * r + s + 3) + (2 * r + s + 3) +
      ((s : ℝ) + 2) + (4 + 2 * r) ≤ Kr / 1000 := by
    have e1 : 40 * (2 : ℝ) ^ s * s ≤ 40 * (4 : ℝ) ^ s * T ^ 2 := by
      have : (s : ℝ) ≤ T ^ 2 := by nlinarith
      have h0 : (0 : ℝ) ≤ 2 ^ s := by positivity
      calc 40 * (2 : ℝ) ^ s * s ≤ 40 * (4 : ℝ) ^ s * s := by gcongr
        _ ≤ 40 * (4 : ℝ) ^ s * T ^ 2 := by gcongr
    have e2 : (101 : ℝ) ≤ 101 * (4 : ℝ) ^ s * T ^ 2 := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ s * T ^ 2 := by nlinarith
      nlinarith
    have e3 : (s : ℝ) * (2 * r + s + 3) + (2 * r + s + 3) + ((s : ℝ) + 2) + (4 + 2 * r) ≤
        10 * (4 : ℝ) ^ s * T ^ 2 := by
      have : (s : ℝ) * (2 * r + s + 3) ≤ T * (3 * T) := by
        apply mul_le_mul hsT (by linarith) (by positivity) (by linarith)
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ s := by linarith
      nlinarith
    linarith
  have hK0 : 0 ≤ Kr := by linarith
  have hKK : 1000 * Kr ≤ Kr ^ 2 := by nlinarith
  have hE0 : 0 < 40 * Kr * 2 ^ s := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hsr : (0 : ℝ) ≤ (s : ℝ) * (2 * r + s + 3) := by positivity
  have h40 : 40 * (2 : ℝ) ^ s * s ≤ Kr / 1000 := by
    have : (0 : ℝ) ≤ 2 * r + s + 3 := by positivity
    linarith
  have h2s : (2 : ℝ) ^ s ≤ Kr / 1000 := by
    have : (2 : ℝ) ^ s ≤ 40 * (2 : ℝ) ^ s * s := by nlinarith
    linarith
  have hK2s : Kr * 2 ^ s ≤ Kr ^ 2 / 1000 := by
    have := mul_le_mul_of_nonneg_left h2s hK0
    have e : Kr * (Kr / 1000) = Kr ^ 2 / 1000 := by ring
    linarith
  have hK24 : Kr ^ 2 ≤ Kr ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK4 : Kr ^ 4 * 1000 ≤ Kr ^ 11 := by
    have h5 : Kr ^ 5 ≤ Kr ^ 11 := pow_le_pow_right₀ hK1 (by norm_num)
    have h4p : 0 ≤ Kr ^ 4 := by positivity
    have : Kr ^ 4 * 1000 ≤ Kr ^ 4 * Kr := mul_le_mul_of_nonneg_left b3 h4p
    have e : Kr ^ 4 * Kr = Kr ^ 5 := by ring
    linarith
  have hK41 : 1 ≤ Kr ^ 4 := one_le_pow₀ hK1
  have hK2K : Kr ≤ Kr ^ 2 := by linarith
  have hp1 : 0 ≤ 40 * (2 : ℝ) ^ s * s := by positivity
  have hsmall' : (s : ℝ) + 2 ≤ Kr / 1000 := by linarith
  have hsr' : (s : ℝ) * (2 * r + s + 3) ≤ Kr / 1000 := by linarith
  have hr' : (2 * (r : ℝ) + s + 3) ≤ Kr / 1000 := by linarith
  have hr'' : (4 + 2 * (r : ℝ)) ≤ Kr / 1000 := by linarith
  have hKs : 0 < Kr * 2 ^ s := by positivity
  have f1 : -(40 * Kr * 2 ^ s) < -(15 * Kr * 2 ^ s) := by linarith
  have f2 : 40 * Kr * 2 ^ s - Kr ^ 11 < -(15 * Kr * 2 ^ s) := by linarith
  have f3 : Kr ^ 4 - Kr ^ 11 < -(15 * Kr * 2 ^ s) := by linarith
  have f4 : Kr ^ 4 + ((s : ℝ) + 2) - Kr ^ 11 < -(30 * Kr) := by linarith
  have f5 : (100 * ((s : ℝ) + 5)) * s * ((s * (2 * (s + 1) ^ 2) : ℕ) : ℝ) - 30 * Kr <
      -(20 * Kr) := by linarith
  have f6 : (100 * ((s : ℝ) + 5)) * s * ((s * (2 * (s + 1) ^ 2) : ℕ) : ℝ) +
      (100 * ((s : ℝ) + 5)) * s - 100 * Kr < -(20 * Kr) := by linarith
  have h1 : 40 * Kr * 2 ^ s * ((s : ℝ) - 1) ≤ 40 * Kr * 2 ^ s * s := by
    have : (s : ℝ) - 1 ≤ s := by linarith
    exact mul_le_mul_of_nonneg_left this hE0.le
  have h2 : 40 * Kr * 2 ^ s * s ≤ Kr * (Kr / 1000) := by
    have := mul_le_mul_of_nonneg_left h40 hK0
    have e : Kr * (40 * (2 : ℝ) ^ s * s) = 40 * Kr * 2 ^ s * s := by ring
    linarith
  have e2 : Kr * (Kr / 1000) = Kr ^ 2 / 1000 := by ring
  have f7 : 1 + 40 * Kr * 2 ^ s * ((s : ℝ) - 1) + (100 * Kr + (s : ℝ) * (2 * r + s + 3)) <
      Kr ^ 2 := by linarith
  exact ⟨f1, f2, f3, f4, f5, f6, f7, by linarith, by linarith, by linarith, hE0, by linarith⟩

/-! ## The weight as a row-coordinate weight -/

/-- The tent coordinates `(R, k)`, `k = 1, …, j_R`, of the mixed weight, with multiplier `D'^k`
(the factor `d^k = D'^k u^k`). -/
def mixedwRows {κ : Type} (order : κ → ℕ) (Dst : ℕ) (hD : 1 ≤ Dst) :
    RowCoordinates (CSampTent order) κ where
  row := fun i => i.1
  order := fun i => i.2.val + 1
  order_pos := fun _ => Nat.le_add_left 1 _
  distinct := by
    rintro ⟨a, k⟩ ⟨b, l⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : k = l := Fin.ext (by omega)
    subst this
    rfl
  multiplier := fun i => Dst ^ (i.2.val + 1)
  multiplier_pos := fun _ => Nat.one_le_pow _ _ hD

/-- `𝒲(y, u)` is the row-coordinate weight of `mixedwRows` with radii `cw N^{−100(s+5) j_R}`. -/
theorem mixedRowWeight_eq {κ : Type} [Fintype κ] (cw N : ℝ) (s : ℕ) (order : κ → ℕ)
    (value : κ → ℝ) (Dst : ℕ) (hD : 1 ≤ Dst) (u : ℤ) :
    mixedRowWeight cw N s order value Dst u =
      (mixedwRows order Dst hD).weight (fun i => cw * csampRadius N (100 * (s + 5)) order i)
        value (fun _ => 0) u := by
  unfold mixedRowWeight RowCoordinates.weight productTentWeight RowCoordinates.coordinate
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun R _ => ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [mixedwRows, csampRadius]
  congr 1
  · push_cast; ring_nf
  · congr 1; push_cast; ring

/-! ## The mean -/

/-- A rational `β` with `β M_b ∈ ℤ` which is not an integer has `‖β‖ ≥ 1/M_b`. -/
theorem mixedw_rat_norm {β : ℚ} {Mb : ℕ} (hM : 1 ≤ Mb) (hβ : (β * Mb).den = 1)
    (hβ1 : β.den ≠ 1) : 1 / (Mb : ℝ) ≤ circleNorm (β : ℝ) := by
  rw [circleNorm_eq_abs_sub_round]
  set δ : ℝ := (β : ℝ) - round (β : ℝ) with hδ
  have hM0 : (0 : ℝ) < Mb := by exact_mod_cast hM
  by_contra hlt
  push Not at hlt
  have hm : ((β * Mb : ℚ) : ℝ) = (((β * Mb).num : ℚ) : ℝ) := by
    rw [Rat.coe_int_num_of_den_eq_one hβ]
  have hint : ∃ z : ℤ, (Mb : ℝ) * δ = z := by
    refine ⟨(β * Mb).num - Mb * round (β : ℝ), ?_⟩
    have : ((β * Mb : ℚ) : ℝ) = (β : ℝ) * Mb := by push_cast; ring
    rw [this] at hm
    push_cast at hm ⊢
    rw [hδ, ← hm]
    ring
  obtain ⟨z, hz⟩ := hint
  have habs : |(z : ℝ)| < 1 := by
    rw [← hz, abs_mul, Nat.abs_cast]
    calc (Mb : ℝ) * |δ| < Mb * (1 / Mb) := mul_lt_mul_of_pos_left hlt hM0
      _ = 1 := by field_simp
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.mp this
  rw [hz0, Int.cast_zero, mul_eq_zero] at hz
  have hδ0 : δ = 0 := hz.resolve_left hM0.ne'
  apply hβ1
  have hβr : (β : ℝ) = ((round (β : ℝ) : ℤ) : ℝ) := by rw [hδ] at hδ0; linarith
  have hβq : β = ((round (β : ℝ) : ℤ) : ℚ) := by exact_mod_cast hβr
  rw [hβq]
  exact Rat.den_intCast _

set_option maxHeartbeats 1600000 in
/-- Paper: eq. `cllt:jointweight` (Section `cllt:mixed-translation`, "The mixed weight and its
mean"), for both weights `𝒲` (`cw = 1`) and `𝒲₂` (`cw = 2`), rational `β` with `β M_b ∈ ℤ`
(`β = 0` in case Z), and the step factor `D' = B₀D₀ ≤ N^{2r+s+3}`. -/
theorem mixedWeightMean_holds : MixedWeightMeanStatement := by
  intro r s hs
  set K : ℕ := mixedK r s with hKdef
  set Kr : ℝ := (K : ℝ) with hKr
  set E : ℝ := 40 * Kr * 2 ^ s with hE
  set nT : ℕ := s * (2 * (s + 1) ^ 2) with hnT
  set Ew : ℝ := (100 * ((s : ℝ) + 5)) * s * (nT : ℝ) with hEw
  set Ar : ℕ := 100 * (s + 5) with hAr
  have hArR : (Ar : ℝ) = 100 * ((s : ℝ) + 5) := by rw [hAr]; push_cast; ring
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ :=
    mixedw_exp_facts (r := r) hs Kr E Ew hKr hE hEw
  set Pc : ℝ := 100 * Kr + (s : ℝ) * (2 * r + s + 3) with hPc
  have ev := (eventually_ge_atTop (4 : ℝ)).and <|
    (csamp_ev_mul_le (s.factorial : ℝ) (p := E * ((s : ℝ) - 1) + Pc) (q := Kr ^ 2)
      (by linarith)).and <|
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 100 * Kr) 2).and <|
    (eventually_constant_le_rpow x11 2).and <|
    (csamp_ev_mul_le (6 * s) x1).and <|
    (csamp_ev_mul_le (18 * 2 ^ s) x2).and <|
    (csamp_ev_mul_le (3 / 2) x3).and <|
    (csamp_ev_mul_le 1 x4).and <|
    (csamp_ev_mul_le 2 x5).and <| csamp_ev_mul_le (8 * nT) x6
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N₀, fun N hN κ ρ _ _ hcard order hord value resv hrow Dst Mb hD1 hDN hM1 hMN U hU cw
    hcw β hβ a ha => ?_⟩
  obtain ⟨hN4, hfac, hH2, hE2, hT1, hT2, hT3, hT4, hT5, hT6⟩ := hN₀ N hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hcw1 : (1 : ℝ) ≤ cw := by rcases hcw with h | h <;> rw [h] <;> norm_num
  have hcw2 : cw ≤ 2 := by rcases hcw with h | h <;> rw [h] <;> norm_num
  have hordle : ∀ R, order R ≤ s := fun R => (hord R).2
  -- the parameters of the budget
  set H : ℕ := ⌊N ^ (100 * Kr)⌋₊ with hHdef
  set Bw : ℕ := ⌊N ^ E⌋₊ with hBwdef
  set F : ℝ := N ^ (Kr ^ 2) with hF
  set gap : ℝ := N ^ (-(Kr ^ 4)) with hgap
  set lgap : ℝ := N ^ (-(Kr ^ 4 + ((s : ℝ) + 2))) with hlgap
  set err : ℝ := N ^ (-(30 * Kr)) with herr
  set Cm : ℝ := (Dst : ℝ) ^ s with hCm
  have hHlo : N ^ (100 * Kr) / 2 ≤ (H : ℝ) := half_le_floor hH2
  have hHhi : (H : ℝ) ≤ N ^ (100 * Kr) := Nat.floor_le (by positivity)
  have hBlo : N ^ E / 2 ≤ (Bw : ℝ) := half_le_floor hE2
  have hBhi : (Bw : ℝ) ≤ N ^ E := Nat.floor_le (by positivity)
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := by linarith
    exact_mod_cast this
  have hBpos : 0 < Bw := by
    have : (0 : ℝ) < Bw := by linarith
    exact_mod_cast this
  have hUpos' : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU
  have hUpos : 0 < U := by exact_mod_cast hUpos'
  have hgap0 : 0 < gap := by positivity
  have hlgap0 : 0 < lgap := by positivity
  have hD0 : (1 : ℝ) ≤ Dst := by exact_mod_cast hD1
  have hM0 : (1 : ℝ) ≤ Mb := by exact_mod_cast hM1
  have hDN' : (Dst : ℝ) ≤ N ^ (2 * (r : ℝ) + s + 3) := by
    have := hDN; push_cast at this; exact this
  have hMN' : (Mb : ℝ) ≤ N ^ ((s : ℝ) + 2) := by
    have := hMN; push_cast at this; exact this
  have hCm1 : 1 ≤ Cm := one_le_pow₀ hD0
  have hCmN : Cm ≤ N ^ ((s : ℝ) * (2 * r + s + 3)) := by
    calc Cm = (Dst : ℝ) ^ s := rfl
      _ ≤ (N ^ (2 * (r : ℝ) + s + 3)) ^ s := pow_le_pow_left₀ (by linarith) hDN' s
      _ = N ^ ((s : ℝ) * (2 * r + s + 3)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hHC : (H : ℝ) * Cm ≤ N ^ Pc := by
    rw [hPc, Real.rpow_add hN0]
    exact mul_le_mul hHhi hCmN (by linarith) (by positivity)
  have hHF : (H : ℝ) * Cm ≤ F := hHC.trans (Real.rpow_le_rpow_of_exponent_le hN1 x8)
  have hHF' : (H : ℝ) ≤ F := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hCm1) hHF
  -- the linear errors
  have hUN : N ^ (Kr ^ 11) ≤ U := by simpa only [hKr] using hU
  have hlin0 : 1 / (2 * (U : ℝ) * lgap) ≤ N ^ (Kr ^ 4 + ((s : ℝ) + 2) - Kr ^ 11) / 2 := by
    have hpos : 0 < N ^ (Kr ^ 11) := by positivity
    have e1 : 1 / (2 * (U : ℝ) * lgap) = N ^ (Kr ^ 4 + ((s : ℝ) + 2)) / (2 * U) := by
      rw [hlgap, Real.rpow_neg hN0.le]; field_simp
    have e2 : N ^ (Kr ^ 4 + ((s : ℝ) + 2) - Kr ^ 11) / 2 =
        N ^ (Kr ^ 4 + ((s : ℝ) + 2)) / (2 * N ^ (Kr ^ 11)) := by
      rw [Real.rpow_sub hN0]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hlinL : 1 / (2 * (U : ℝ) * lgap) ≤ err := by
    have h1 := hT4; rw [one_mul] at h1
    have h2 := Real.rpow_nonneg hN0.le (Kr ^ 4 + ((s : ℝ) + 2) - Kr ^ 11)
    linarith
  have hgl : lgap ≤ gap := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hlin : 1 / (2 * (U : ℝ) * gap) ≤ err := by
    refine le_trans ?_ hlinL
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hgl (by positivity)
  have hlinG : 1 / (2 * (U : ℝ) * gap) ≤ N ^ (Kr ^ 4) / N ^ (Kr ^ 11) / 2 := by
    have hpos : 0 < N ^ (Kr ^ 11) := by positivity
    have e1 : 1 / (2 * (U : ℝ) * gap) = N ^ (Kr ^ 4) / (2 * U) := by
      rw [hgap, Real.rpow_neg hN0.le]; field_simp
    have e2 : N ^ (Kr ^ 4) / N ^ (Kr ^ 11) / 2 = N ^ (Kr ^ 4) / (2 * N ^ (Kr ^ 11)) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have herr1 : err ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have herr0 : 0 ≤ err := by positivity
  -- the Fourier budget
  have budget : RowFourierBudget s Bw U H Cm F gap err := by
    refine ⟨herr0, hHF, fun deg hd2 hds => ?_, fun deg hd2 hds => ?_⟩
    · -- higher coefficients
      have hf : (deg.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hds
      have hBpow : (Bw : ℝ) ^ (deg - 1) ≤ N ^ (E * ((s : ℝ) - 1)) := by
        have hNE1 : 1 ≤ N ^ E := Real.one_le_rpow hN1 x11.le
        calc (Bw : ℝ) ^ (deg - 1) ≤ (N ^ E) ^ (deg - 1) := pow_le_pow_left₀ (by positivity) hBhi _
          _ ≤ (N ^ E) ^ (s - 1) := pow_le_pow_right₀ hNE1 (by omega)
          _ = N ^ (E * ((s : ℝ) - 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
            congr 2
            rw [Nat.cast_sub hs, Nat.cast_one]
      calc (deg.factorial : ℝ) * (Bw : ℝ) ^ (deg - 1) * ((H : ℝ) * Cm)
          ≤ s.factorial * N ^ (E * ((s : ℝ) - 1)) * N ^ Pc := by gcongr
        _ = s.factorial * N ^ (E * ((s : ℝ) - 1) + Pc) := by
            rw [mul_assoc, ← Real.rpow_add hN0]
        _ ≤ F := hfac
    · -- higher errors
      have hd1 : ((deg - 1 : ℕ) : ℝ) ≤ s := by
        have : deg - 1 ≤ s := by omega
        exact_mod_cast this
      have ha1 : ((deg - 1 : ℕ) : ℝ) / (Bw : ℝ) ≤ 2 * s * N ^ (-E) := by
        rw [Real.rpow_neg hN0.le, div_le_iff₀ (by exact_mod_cast hBpos)]
        have hNE : 0 < N ^ E := by positivity
        calc ((deg - 1 : ℕ) : ℝ) ≤ s := hd1
          _ = 2 * s * (N ^ E)⁻¹ * (N ^ E / 2) := by field_simp
          _ ≤ 2 * s * (N ^ E)⁻¹ * Bw := by gcongr
      have ha2 : vdError (deg - 1) Bw U ≤ 6 * 2 ^ s * N ^ (E - Kr ^ 11) := by
        unfold vdError
        rw [Real.rpow_sub hN0]
        have h2 : (2 : ℝ) ^ (deg - 1) - 1 ≤ 2 ^ s := by
          have : (2 : ℝ) ^ (deg - 1) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have h20 : 0 ≤ (2 : ℝ) ^ (deg - 1) - 1 := by
          have : (1 : ℝ) ≤ 2 ^ (deg - 1) := one_le_pow₀ (by norm_num)
          linarith
        have hU' : N ^ (Kr ^ 11) ≤ U := by simpa only [hKr] using hU
        calc 6 * ((2 : ℝ) ^ (deg - 1) - 1) * Bw / U ≤ 6 * 2 ^ s * N ^ E / N ^ (Kr ^ 11) := by
              apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hU'
          _ = 6 * 2 ^ s * (N ^ E / N ^ (Kr ^ 11)) := by ring
      have hpow : err ^ (2 ^ (s - 1)) ≤ err ^ (2 ^ (deg - 1)) :=
        pow_le_pow_of_le_one herr0 herr1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have herrpow : err ^ (2 ^ (s - 1)) = N ^ (-(15 * Kr * 2 ^ s)) := by
        rw [herr, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        congr 1
        push_cast
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
      have h1 := hT1
      have h2 := hT2
      have h3 := hT3
      rw [Real.rpow_sub hN0] at h2 h3
      rw [Real.rpow_sub hN0] at ha2
      calc ((deg - 1 : ℕ) : ℝ) / (Bw : ℝ) + vdError (deg - 1) Bw U + 1 / (2 * (U : ℝ) * gap)
          ≤ 2 * s * N ^ (-E) + 6 * 2 ^ s * (N ^ E / N ^ (Kr ^ 11)) +
              N ^ (Kr ^ 4) / N ^ (Kr ^ 11) / 2 := by linarith
        _ ≤ N ^ (-(15 * Kr * 2 ^ s)) := by linarith
        _ = err ^ (2 ^ (s - 1)) := herrpow.symm
        _ ≤ err ^ (2 ^ (deg - 1)) := hpow
  -- the radii and the final numerical bound
  set radius : CSampTent order → ℝ := fun i => cw * csampRadius N Ar order i with hradius
  have hr : ∀ i, 0 < radius i := fun i =>
    mul_pos (by linarith) (csampRadius_pos hN0 Ar order i)
  have hordT : ∀ i : CSampTent order, (mixedwRows order Dst hD1).order i ≤ s := fun i => by
    have := i.2.2; have := hordle i.1
    change i.2.val + 1 ≤ s
    omega
  have hrlo : ∀ i, N ^ (-((Ar : ℝ) * s)) ≤ radius i := fun i => by
    have h1 : N ^ (-((Ar : ℝ) * s)) ≤ csampRadius N Ar order i := by
      unfold csampRadius
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have : (order i.1 : ℝ) ≤ s := by exact_mod_cast hordle i.1
      have : (Ar : ℝ) * order i.1 ≤ Ar * s := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
    calc N ^ (-((Ar : ℝ) * s)) ≤ csampRadius N Ar order i := h1
      _ = 1 * csampRadius N Ar order i := (one_mul _).symm
      _ ≤ radius i := mul_le_mul_of_nonneg_right hcw1 (csampRadius_pos hN0 Ar order i).le
  have hrhalf : ∀ i, radius i ≤ 1 / 2 := fun i => by
    have ho : 1 ≤ order i.1 := Nat.one_le_iff_ne_zero.mpr fun h => by
      have := i.2.2; omega
    have h1 : csampRadius N Ar order i ≤ N ^ (-(1 : ℝ)) := by
      unfold csampRadius
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hA1 : (1 : ℝ) ≤ Ar := by rw [hArR]; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      have ho1 : (1 : ℝ) ≤ order i.1 := by exact_mod_cast ho
      have : (1 : ℝ) ≤ (Ar : ℝ) * order i.1 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (Ar : ℝ) * order i.1 := mul_le_mul hA1 ho1 zero_le_one (by positivity)
      linarith
    have h2 : N ^ (-(1 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hN4
    have h3 := csampRadius_pos hN0 Ar order i
    calc radius i = cw * csampRadius N Ar order i := rfl
      _ ≤ 2 * (1 / 4) := mul_le_mul hcw2 (h1.trans h2) h3.le (by norm_num)
      _ = 1 / 2 := by norm_num
  have hcardT : (Fintype.card (CSampTent order) : ℝ) ≤ nT := by
    have := csamp_card_tent_le s order hordle
    have hk : Fintype.card κ ≤ 2 * (s + 1) ^ 2 := by omega
    have h2 : s * Fintype.card κ ≤ nT := Nat.mul_le_mul_left s hk
    exact_mod_cast this.trans h2
  have hIRP : inverseRadiusProduct radius ≤ N ^ Ew := by
    refine (csamp_inverseRadiusProduct_le hcw1 hN1 Ar s order hordle).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    rw [hEw, ← hArR]
    exact mul_le_mul_of_nonneg_left hcardT (by positivity)
  have hIRP0 : 0 ≤ inverseRadiusProduct radius := by
    unfold inverseRadiusProduct
    exact Finset.prod_nonneg fun i _ => (inv_pos.mpr (hr i)).le
  have hsum : ∑ i, 2 / (radius i * (H : ℝ)) ≤ nT * (4 * N ^ ((Ar : ℝ) * s - 100 * Kr)) := by
    have hterm : ∀ i, 2 / (radius i * (H : ℝ)) ≤ 4 * N ^ ((Ar : ℝ) * s - 100 * Kr) := by
      intro i
      have hpos : 0 < N ^ (-((Ar : ℝ) * s)) * (N ^ (100 * Kr) / 2) := by positivity
      calc 2 / (radius i * (H : ℝ)) ≤ 2 / (N ^ (-((Ar : ℝ) * s)) * (N ^ (100 * Kr) / 2)) :=
            div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul (hrlo i) hHlo
              (by positivity) (hr i).le)
        _ = 4 * N ^ ((Ar : ℝ) * s - 100 * Kr) := by
            rw [Real.rpow_sub hN0, Real.rpow_neg hN0.le]
            field_simp
            ring
    calc ∑ i, 2 / (radius i * (H : ℝ)) ≤
          ∑ _i : CSampTent order, 4 * N ^ ((Ar : ℝ) * s - 100 * Kr) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card (CSampTent order) : ℝ) * (4 * N ^ ((Ar : ℝ) * s - 100 * Kr)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ nT * (4 * N ^ ((Ar : ℝ) * s - 100 * Kr)) := by gcongr
  have hfinal : inverseRadiusProduct radius * err +
      inverseRadiusProduct radius * ∑ i, 2 / (radius i * (H : ℝ)) ≤ N ^ (-(20 * Kr)) := by
    have hA1 : inverseRadiusProduct radius * err ≤ N ^ (Ew - 30 * Kr) := by
      rw [Real.rpow_sub hN0, herr, Real.rpow_neg hN0.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hIRP (by positivity)
    have hA2 : inverseRadiusProduct radius * ∑ i, 2 / (radius i * (H : ℝ)) ≤
        4 * nT * N ^ (Ew + (Ar : ℝ) * s - 100 * Kr) := by
      calc inverseRadiusProduct radius * ∑ i, 2 / (radius i * (H : ℝ))
          ≤ N ^ Ew * (nT * (4 * N ^ ((Ar : ℝ) * s - 100 * Kr))) :=
            mul_le_mul hIRP hsum (Finset.sum_nonneg fun i _ => by
              have := hr i; positivity) (by positivity)
        _ = 4 * nT * N ^ (Ew + (Ar : ℝ) * s - 100 * Kr) := by
            rw [show Ew + (Ar : ℝ) * s - 100 * Kr = Ew + ((Ar : ℝ) * s - 100 * Kr) by ring,
              Real.rpow_add hN0]
            ring
    rw [hArR] at hA2
    linarith
  -- the row tests for the constrained rows alone
  have tests : RowNonresonance value F gap := by
    intro f hf hfb
    have hg : (Sum.elim f (fun _ => (0 : ℤ)) : κ ⊕ ρ → ℤ) ≠ 0 := by
      intro h0
      apply hf
      funext x
      have := congrFun h0 (Sum.inl x)
      simpa using this
    have := hrow (Sum.elim f (fun _ => 0)) hg (fun x => by
      cases x with
      | inl x => simpa using hfb x
      | inr x => simp only [Sum.elim_inr, Int.cast_zero, abs_zero]; positivity)
    simpa [Fintype.sum_sum_type] using this
  have hmult : ∀ i, ((mixedwRows order Dst hD1).multiplier i : ℝ) ≤ Cm := fun i => by
    simp only [mixedwRows, hCm]
    push_cast
    exact pow_le_pow_right₀ hD0 (by have := i.2.2; have := hordle i.1; omega)
  have hweq : ∀ u : ℤ, mixedRowWeight cw N s order value Dst u =
      (mixedwRows order Dst hD1).weight radius value (fun _ => 0) u := fun u =>
    mixedRowWeight_eq cw N s order value Dst hD1 u
  by_cases hcase : β.den = 1 ∧ a = 0
  · obtain ⟨hβ1, ha0⟩ := hcase
    subst ha0
    rw [if_pos ⟨hβ1, rfl⟩]
    have htw : ∀ u : ℤ, eR ((u : ℝ) * ((β : ℝ) + ∑ i, ((0 : ρ → ℤ) i : ℝ) * resv i)) = 1 := by
      intro u
      have hβz : (β : ℝ) = ((β.num : ℤ) : ℝ) := by
        rw [← Rat.coe_int_num_of_den_eq_one hβ1]; push_cast; rfl
      rw [cneg_eR_eq_e]
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, hβz]
      exact_mod_cast e_intCast (u * β.num)
    simp_rw [htw, mul_one, hweq]
    refine le_trans ?_ hfinal
    exact (mixedwRows order Dst hD1).weight_mean_one value (fun _ => 0) radius hr hrhalf hBpos
      hUpos hH1 1 hordT (by linarith) hgap0 hmult tests budget hlin
  · rw [if_neg hcase, sub_zero]
    refine le_trans ?_ hfinal
    set tw : ℝ := (β : ℝ) + ∑ i, (a i : ℝ) * resv i with htwdef
    have hfun : (fun u : ℤ => (mixedRowWeight cw N s order value Dst u : ℂ) *
        eR ((u : ℝ) * tw)) = fun u => ((mixedwRows order Dst hD1).weight radius value
          (fun _ => 0) u : ℂ) * GelfondSarnak.e (tw * u) := by
      funext u
      rw [hweq, cneg_eR_eq_e, mul_comm (u : ℝ)]
    rw [hfun]
    have avoid : LinearRowAvoidance value (fun _ => Dst) (H : ℝ) tw lgap := by
      intro f hfb
      set x : ℝ := tw + ∑ R, (f R : ℝ) * ((fun _ => Dst) R : ℝ) * value R with hx
      by_cases hfa : f = 0 ∧ a = 0
      · obtain ⟨hf0, ha0⟩ := hfa
        have hβ1 : β.den ≠ 1 := fun h => hcase ⟨h, ha0⟩
        have hxβ : x = β := by
          rw [hx, htwdef, hf0, ha0]; simp
        rw [hxβ]
        refine le_trans ?_ (mixedw_rat_norm hM1 hβ hβ1)
        have h1 : lgap ≤ N ^ (-((s : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by
            have : 0 ≤ Kr ^ 4 := by positivity
            linarith)
        have h2 : N ^ (-((s : ℝ) + 2)) ≤ 1 / (Mb : ℝ) := by
          rw [Real.rpow_neg hN0.le, ← one_div]
          exact one_div_le_one_div_of_le (by linarith) hMN'
        linarith
      · -- a nonzero integral combination of all rows after multiplying by `M_b`
        set g : κ ⊕ ρ → ℤ := Sum.elim (fun R => (Mb : ℤ) * Dst * f R)
          (fun i => (Mb : ℤ) * a i) with hg
        have hg0 : g ≠ 0 := by
          intro h0
          apply hfa
          have hM0' : (Mb : ℤ) ≠ 0 := by exact_mod_cast (show Mb ≠ 0 by omega)
          have hD0' : (Dst : ℤ) ≠ 0 := by exact_mod_cast (show Dst ≠ 0 by omega)
          refine ⟨funext fun R => ?_, funext fun i => ?_⟩
          · have := congrFun h0 (Sum.inl R)
            simp only [hg, Sum.elim_inl, Pi.zero_apply, mul_eq_zero, hM0', hD0', false_or]
              at this
            exact this
          · have := congrFun h0 (Sum.inr i)
            simp only [hg, Sum.elim_inr, Pi.zero_apply, mul_eq_zero, hM0', false_or] at this
            exact this
        have hgb : ∀ c, |(g c : ℝ)| ≤ N ^ (Kr ^ 2) := by
          intro c
          cases c with
          | inl R =>
            simp only [hg, Sum.elim_inl]
            push_cast
            rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
            calc (Mb : ℝ) * Dst * |(f R : ℝ)| ≤ N ^ ((s : ℝ) + 2) * N ^ (2 * (r : ℝ) + s + 3) *
                  N ^ (100 * Kr) := by
                  gcongr
                  exact (hfb R).trans hHhi
              _ = N ^ (((s : ℝ) + 2) + 100 * Kr + (2 * r + s + 3)) := by
                  rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
              _ ≤ N ^ (Kr ^ 2) := Real.rpow_le_rpow_of_exponent_le hN1 x9
          | inr i =>
            simp only [hg, Sum.elim_inr]
            push_cast
            rw [abs_mul, Nat.abs_cast]
            have hai := ha i
            push_cast at hai
            calc (Mb : ℝ) * |(a i : ℝ)| ≤ N ^ ((s : ℝ) + 2) * N ^ (4 + 2 * (r : ℝ)) := by
                  gcongr
              _ = N ^ (((s : ℝ) + 2) + (4 + 2 * r)) := by rw [← Real.rpow_add hN0]
              _ ≤ N ^ (Kr ^ 2) := Real.rpow_le_rpow_of_exponent_le hN1 x10
        have hr' := hrow g hg0 hgb
        have hcomb : ∑ c, (g c : ℝ) * Sum.elim value resv c =
            (Mb : ℝ) * x - (Mb : ℝ) * β := by
          rw [Fintype.sum_sum_type]
          simp only [hg, Sum.elim_inl, Sum.elim_inr, hx, htwdef]
          push_cast
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          have e1 : ∑ x, (Mb : ℝ) * ((f x : ℝ) * Dst * value x) =
              ∑ x, (Mb : ℝ) * Dst * f x * value x := Finset.sum_congr rfl fun _ _ => by ring
          have e2 : ∑ i, (Mb : ℝ) * ((a i : ℝ) * resv i) = ∑ i, (Mb : ℝ) * a i * resv i :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [e1, e2]; ring
        have hMβ : ∃ z : ℤ, (Mb : ℝ) * β = z := by
          refine ⟨(β * Mb).num, ?_⟩
          have := Rat.coe_int_num_of_den_eq_one hβ
          have h2 : (((β * Mb).num : ℚ) : ℝ) = ((β * Mb : ℚ) : ℝ) := by rw [this]
          push_cast at h2
          rw [h2]; ring
        obtain ⟨z, hz⟩ := hMβ
        rw [hcomb, hz, circleNorm_sub_int] at hr'
        have hle := circleNorm_nat_mul_le Mb x
        have hMpos : (0 : ℝ) < Mb := by linarith
        have h1 : gap / Mb ≤ circleNorm x := by
          rw [div_le_iff₀ hMpos]; linarith
        have h2 : lgap ≤ gap / Mb := by
          rw [le_div_iff₀ hMpos]
          have e : lgap = gap * N ^ (-((s : ℝ) + 2)) := by
            rw [hlgap, hgap, ← Real.rpow_add hN0]; congr 1; ring
          rw [e]
          have hMN2 : (Mb : ℝ) * N ^ (-((s : ℝ) + 2)) ≤ 1 := by
            rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
            exact hMN'
          calc gap * N ^ (-((s : ℝ) + 2)) * Mb = gap * (Mb * N ^ (-((s : ℝ) + 2))) := by ring
            _ ≤ gap * 1 := mul_le_mul_of_nonneg_left hMN2 hgap0.le
            _ = gap := mul_one _
        exact h2.trans h1
    exact (mixedwRows order Dst hD1).weight_twisted_mean value (fun _ => 0) radius hr hrhalf
      (fun _ => Dst) (fun i hi => by simp only [mixedwRows] at hi ⊢; rw [hi, pow_one])
      tw hBpos hUpos hH1 1 hordT (by linarith) hgap0 hlgap0 hmult tests avoid budget hlinL

end GelfondSarnak.LocalLaws
