import GelfondSarnak.LocalLaws.MixedLargeQSBox
import GelfondSarnak.LocalLaws.MixedLargeQSRoot

/-!
# Mixed character bounds, case Q: the tests of Type I

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, case Q, Type I (`g = 1`,
multiplier `m₁`): the tests `MixedLocalHypQ` on the data measure of the retained points of a box,
given the outputs of the weighted translation (row independence at the retained points, total
mass at most two), the frame bound of the labels and explicit size conditions at the scale `N`.

* `mixedQPP`: the polynomial data `P(m_i(y + z))` with `B₀ = B_p`, `D₀ = mixedQD0`;
* `mixedQ_Bp_den`: `B_p P` has integral coefficients;
* `mixedQ_root_scale`: the frame bound `R_0^s |k · v_b| ≤ η₀` (`|k| ≤ N^{1/10}`) gives the same
  bound for the coordinates `C v_b` and `|k| ≤ N^{1/20}` when `C ≤ ⌊N^{1/20}⌋`;
* `mixedQ_hyp_typeI`: the tests of Type I.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

theorem mixedQ_radix_one_le {q : ℕ} (hq : 1 ≤ q) (ε N : ℝ) : 1 ≤ mixedQRadix q ε N := by
  unfold mixedQRadix; exact Nat.one_le_pow _ _ (by omega)

theorem mixedQD0_pos {q : ℕ} (hq : 1 ≤ q) (s : ℕ) (ε N : ℝ) : 1 ≤ mixedQD0 q s ε N := by
  unfold mixedQD0; exact Nat.one_le_pow _ _ (mixedQ_radix_one_le hq ε N)

/-- The polynomial data of case Q: `P(m_i(y + z))`, `B₀ = B_p`, `D₀ = Q^{h_* − ⌈(1/4) log_Q N⌉}`. -/
def mixedQPP {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) {q : ℕ} (hq : 2 ≤ q) (ng : ℕ)
    (hng : ng = 1 ∨ ng = 2) (cs : MixedShapeConsts) (ε N : ℝ) (mm : Fin ng → ℤ)
    (hmm : ∀ i, mm i ≠ 0) : MixedQSPoly (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) where
  P := P
  deg := rfl
  B₀ := csmp4Bp P
  B₀_pos := csmp4Bp_pos P
  D₀ := mixedQD0 q P.natDegree ε N
  D₀_pos := mixedQD0_pos (by omega) _ ε N
  mm := mm
  mm_ne := hmm

/-- `B_p P` has integral coefficients. -/
theorem mixedQ_Bp_den (P : Polynomial ℚ) (i : ℕ) : ((csmp4Bp P : ℚ) * P.coeff i).den = 1 := by
  by_cases hi : i ≤ P.natDegree
  · rw [mul_comm, ← csmp4A_eq P hi]; exact Rat.den_intCast _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; rfl

/-- The frame bound at `|k| ≤ N^{1/10}` gives the bound for `C v` at `|k| ≤ N^{1/20}`
(scale `k` by `M = ⌊N^{1/20}⌋ ≥ C`). -/
theorem mixedQ_root_scale {d : ℕ} (s R₀ : ℕ) {N C η₀ υ : ℝ} (hN : 1 ≤ N) (hυ : υ ≤ 1 / 20)
    (v : Fin d → ℝ) (hC0 : 0 ≤ C) (hCM : C ≤ ⌊N ^ (1 / 20 : ℝ)⌋₊)
    (hv : ∀ k : Fin d → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ (1 / 10 : ℝ)) →
      (R₀ : ℝ) ^ s * |cupRow k v| ≤ η₀) :
    ∀ k : Fin d → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
      (R₀ : ℝ) ^ s * |cupRow k (fun m => C * v m)| ≤ η₀ := by
  intro k hk
  set M : ℕ := ⌊N ^ (1 / 20 : ℝ)⌋₊ with hM
  have hN0 : 0 < N := by linarith
  have hN20 : (1 : ℝ) ≤ N ^ (1 / 20 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hN20)
  have hMle : (M : ℝ) ≤ N ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hk' : ∀ m, |((M * k m : ℤ) : ℝ)| ≤ N ^ (1 / 10 : ℝ) := by
    intro m
    have h1 : |(k m : ℝ)| ≤ N ^ (1 / 20 : ℝ) :=
      (hk m).trans (Real.rpow_le_rpow_of_exponent_le hN hυ)
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    calc (M : ℝ) * |(k m : ℝ)| ≤ N ^ (1 / 20 : ℝ) * N ^ (1 / 20 : ℝ) :=
          mul_le_mul hMle h1 (abs_nonneg _) (by positivity)
      _ = N ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
  have h1 := hv (fun m => (M : ℤ) * k m) hk'
  have hrow : cupRow (fun m => (M : ℤ) * k m) v = (M : ℝ) * cupRow k v := by
    unfold cupRow; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; push_cast; ring
  have hrowC : cupRow k (fun m => C * v m) = C * cupRow k v := by
    unfold cupRow; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
  rw [hrow, abs_mul, Nat.abs_cast] at h1
  rw [hrowC, abs_mul, abs_of_nonneg hC0]
  have hR : (0 : ℝ) ≤ (R₀ : ℝ) ^ s := by positivity
  calc (R₀ : ℝ) ^ s * (C * |cupRow k v|) ≤ (R₀ : ℝ) ^ s * ((M : ℝ) * |cupRow k v|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCM (abs_nonneg _)) hR
    _ = (R₀ : ℝ) ^ s * ((M : ℝ) * |cupRow k v|) := rfl
    _ ≤ η₀ := by linarith [h1]

open Classical in
set_option maxHeartbeats 2000000 in
/-- Paper: `cllt:mixed-tests`, case Q, Type I: the tests of case Q on the data measure of the
retained points of a box `[A₀, A₀ + L) ⊂ [Y, 2Y)`, with the weight of all rows
(`s' = s + 1`, `lset = {s}`, rows `α y^ρ`). -/
theorem mixedQ_hyp_typeI {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) {υ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 20)
    {CA Lstar : ℝ} (hCA : 0 ≤ CA) (hL : 0 < Lstar + 1) {ε N Y : ℝ} (hY1 : 1 ≤ Y) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hsc : MixedQScaleOK q ε N) (m₁ : ℕ) (hm₁ : 1 ≤ m₁)
    (hne : Nonempty (MixedQLab 1 (mixedQnO q P.natDegree Lstar ε N)
      (mixedQnZ q P.natDegree Lstar ε N)))
    (hroot : ∀ (b : (mixedQFrame 1 q P.natDegree Lstar ε N hne).L) (k : Fin 2 → ℤ),
      (∀ m, |(k m : ℝ)| ≤ N ^ (1 / 10 : ℝ)) →
      (mixedQR0 q P.natDegree ε N : ℝ) ^ P.natDegree *
        |cupRow k ((mixedQFrame 1 q P.natDegree Lstar ε N hne).v b)| ≤ N ^ (-(6 / 10 : ℝ)))
    (A₀ : ℤ) (L : ℕ) (bad : Finset ℤ) (U : ℕ)
    (hind : ∀ n < L, A₀ + n ∉ bad → CSampRowIndep 1 1 (P.natDegree + 1) {P.natDegree}
      (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) N (mixedK 1 (P.natDegree + 1))
      ((A₀ + n : ℤ) : ℝ))
    (hmass : Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
      cupRealMean U (fun u => mixedsW 1 (P.natDegree + 1) {P.natDegree} 1 N
        (mixedQD0 q P.natDegree ε N) (costsAlpha mixedZeckA) (fun _ => (1 : ℤ))
        ((A₀ + n : ℤ) : ℝ) u) ≤ 2)
    (hbox : ∀ n < L, Y ≤ ((A₀ + n : ℤ) : ℝ) ∧ ((A₀ + n : ℤ) : ℝ) < 2 * Y)
    -- root sizes
    (hC : (P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree ≤ N ^ (1 / 1000 : ℝ))
    (hB24 : 2 / (1 / (csmp4Bp P : ℝ)) ≤ N ^ (24 / 100 : ℝ)) (h4 : 4 ≤ N ^ (99 / 1000 : ℝ))
    (hM : N ^ (1 / 1000 : ℝ) ≤ ⌊N ^ (1 / 20 : ℝ)⌋₊)
    -- Zeckendorf affine sizes
    {Ca : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca)
    (hT : (mixedQT q ε N : ℝ) ≤ N) (hB2 : ((csmp4Bp P * 1 : ℕ) : ℝ) ≤ N ^ 2)
    (hZ : ((P.natDegree : ℝ) + 1) ^ 4 * (Ca * 48 ^ P.natDegree * 1 ^ P.natDegree * 1 *
        |((m₁ : ℤ) : ℝ)| ^ P.natDegree *
        N ^ (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ))) ≤ N ^ (-(2 * mixedAstar P.natDegree)))
    -- slope
    (hmean : ∀ y : ℝ, CSampRowIndep 1 1 (P.natDegree + 1) {P.natDegree} (costsAlpha mixedZeckA)
      (fun _ => (1 : ℤ)) N (mixedK 1 (P.natDegree + 1)) y → ∀ β : ℚ,
      (β * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (mixedsW 1 (P.natDegree + 1) {P.natDegree} 1 N
        (mixedQD0 q P.natDegree ε N) (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) y u : ℂ) *
          eR ((u : ℝ) * β)) - (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ))
    {Csl : ℝ}
    (hsl : ∀ Gd : Finset ℤ, Gd ⊆ Finset.Ico (⌈Y⌉₊ : ℤ) (2 * ⌈Y⌉₊) →
      ∀ W : ℤ → ℤ → ℝ, (∀ y u, 0 ≤ W y u) →
      (∀ y ∈ Gd, ∀ β : ℚ, (β * mixedQMb q P.natDegree ε N).den = 1 →
        ‖intervalMean 1 U (fun u => (W y u : ℂ) * eR ((u : ℝ) * β)) -
          (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) →
      ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) →
        ((⌈Y⌉₊ : ℝ) * U)⁻¹ * ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
          (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
              (mixedQCS υ hυ CA Lstar hCA hL)) ε N
              (fun _ => mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) u m₁ y x)
            then 0 else W y u) ≤ Csl * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ))
    (hCsl : 2 * (Csl * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ)) ≤ ((mixedQRadix q ε N : ℝ))⁻¹) :
    MixedLocalHypQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) (mixedQFrame 1 q P.natDegree Lstar ε N hne) ε N
      (mixedQDataOf (mixedQPP hP1 hq 1 (Or.inl rfl) (mixedQCS υ hυ CA Lstar hCA hL) ε N
          (fun _ => (m₁ : ℤ)) (fun _ => by exact_mod_cast (show m₁ ≠ 0 by omega)))
        (csmp3Jg A₀ L bad) U Y (by linarith)
        (fun y u => mixedsW 1 (P.natDegree + 1) {P.natDegree} 1 N (mixedQD0 q P.natDegree ε N)
          (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) (y : ℝ) u)
        (fun y u => mixedsW_nonneg one_pos (by linarith [hsc.N_gt]) _ _ _ _ _)) := by
  set pp := mixedQPP hP1 hq 1 (Or.inl rfl) (mixedQCS υ hυ CA Lstar hCA hL) ε N
    (fun _ => (m₁ : ℤ)) (fun _ => by exact_mod_cast (show m₁ ≠ 0 by omega)) with hpp
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hm0 : ((m₁ : ℤ) : ℝ) ≠ 0 := by rw [Int.cast_natCast]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mass
    exact mixedQ_mass_le_two pp U Y _ A₀ L bad _ _ hmass
  · -- root
    intro ι _ b
    set C : ℝ := (P.leadingCoeff : ℝ) * ((m₁ : ℤ) : ℝ) ^ P.natDegree with hCd
    have hC1 : 1 / (csmp4Bp P : ℝ) ≤ C := by
      have := mixedQ_lead_ge pp hlead (mixedQ_Bp_den P _) ⟨0, Nat.one_pos⟩
      rw [abs_of_pos (by
        have : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
        have : (0 : ℝ) < ((m₁ : ℤ) : ℝ) ^ P.natDegree := by
          rw [Int.cast_natCast]; positivity
        positivity)] at this
      exact this
    have hCN : C ≤ N ^ (1 / 1000 : ℝ) := by rw [hCd, Int.cast_natCast]; exact hC
    have hB0 : (0 : ℝ) < 1 / (csmp4Bp P : ℝ) := by
      have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast csmp4Bp_pos P
      positivity
    obtain ⟨hc1, hc2⟩ := mixedQ_root_typeI_sizes (s := P.natDegree) hq hε hε1 (υ := υ)
      (by linarith [hυ.2]) hsc hB0 hC1 hCN hB24 h4
    have hq' := mixedQ_root_scale P.natDegree (mixedQR0 q P.natDegree ε N) hN1.le hυ.2
      ((mixedQFrame 1 q P.natDegree Lstar ε N hne).v b) (hB0.le.trans hC1) (hCN.trans hM) (hroot b)
    exact mixedQ_root_of_sizes P.natDegree (mixedQR0 q P.natDegree ε N) N υ (N ^ (-(6 / 10 : ℝ))) _ _ hq' hc1 hc2
  · -- Zeckendorf affine relation
    intro ι hι i j z t hz ht
    have hw := mixedQ_mass_pos pp _ U Y _ _ _ ι hι
    set y := (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1 with hy
    set u := (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 with hu
    have hW : csampRowWeight 1 1 (P.natDegree + 1) {P.natDegree} 1 N (100 * (P.natDegree + 1 + 5)) (costsAlpha mixedZeckA)
        (fun _ => (1 : ℤ)) (y : ℝ) ((mixedQD0 q P.natDegree ε N : ℤ) * (u : ℤ)) ≠ 0 := hw
    have hnear := mixedQ_near_typeI hN1.le (100 * (P.natDegree + 1 + 5)) (costsAlpha mixedZeckA) (m₁ : ℤ)
      (by exact_mod_cast (show m₁ ≠ 0 by omega)) y _ hW
    have h := mixedQ_zeck_of_near P (by omega) hN1.le hT hB2 hCa (by positivity) (m₁ : ℤ) y
      (mixedQD0 q P.natDegree ε N) u hnear z t hz ht
    exact h.trans hZ
  · -- integrality
    intro ι _ i j z
    exact mixedQPoly_integral_all hP _ _ z
  · -- the exact congruence
    intro ι _ x _ _ i j z _ hzx t _
    obtain ⟨k, hk⟩ := mixedQ_jointlow (csmp4Bp_pos P) (mixedQ_Bp_den P) hε hsc
      ((csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℤ) (m₁ : ℤ)
      (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1 x z t hzx
    refine ⟨k, ?_⟩
    have e : (((csmp4Bp P * mixedQD0 q P.natDegree ε N * (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℕ)) : ℝ) =
        (((csmp4Bp P : ℤ) * mixedQD0 q P.natDegree ε N * ((csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℤ) :
          ℤ) : ℝ) := by push_cast; ring
    change (mixedQPoly P (m₁ : ℤ) (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1).eval ((z : ℝ) +
      (((csmp4Bp P * mixedQD0 q P.natDegree ε N * (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℕ)) : ℝ) * t) =
        _ + ((mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
          ((csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℤ) (m₁ : ℤ)
          (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1 x : ℤ) : ℝ) * t + _
    rw [e]
    exact hk
  · -- slope tests
    refine mixedQ_slope_of pp _ U Y _ _ _ ε N (1 * ((mixedQRadix q ε N : ℝ))⁻¹)
      (fun x hx1 hx2 => ?_) (by positivity)
    set Yc : ℕ := ⌈Y⌉₊ with hYc
    have hYc1 : Y ≤ Yc := Nat.le_ceil Y
    have hYc2 : (Yc : ℝ) ≤ 2 * Y := by
      have := Nat.ceil_lt_add_one hY0.le; linarith
    have hGd : csmp3Jg A₀ L bad ⊆ Finset.Ico (Yc : ℤ) (2 * Yc) := by
      intro y hy
      obtain ⟨n, hn, -, rfl⟩ := csmp3Jg_mem hy
      obtain ⟨h1, h2⟩ := hbox n hn
      rw [Finset.mem_Ico]
      constructor
      · have hnn : (0 : ℤ) ≤ A₀ + n := by
          have : (0 : ℝ) ≤ ((A₀ + n : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        have hcast : (((A₀ + n).toNat : ℕ) : ℝ) = ((A₀ + n : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        have hle : Yc ≤ (A₀ + n).toNat := Nat.ceil_le.mpr (by rw [hcast]; exact h1)
        have h3 : ((Yc : ℕ) : ℤ) ≤ (((A₀ + n).toNat : ℕ) : ℤ) := by exact_mod_cast hle
        rwa [Int.toNat_of_nonneg hnn] at h3
      · have : ((A₀ + n : ℤ) : ℝ) < 2 * (Yc : ℝ) := by linarith
        exact_mod_cast this
    have hmeanG : ∀ y ∈ csmp3Jg A₀ L bad, ∀ β : ℚ, (β * mixedQMb q P.natDegree ε N).den = 1 →
        ‖intervalMean 1 U (fun u => ((mixedsW 1 (P.natDegree + 1) {P.natDegree} 1 N (mixedQD0 q P.natDegree ε N)
          (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) (y : ℝ) u : ℝ) : ℂ) * eR ((u : ℝ) * β)) -
          (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ) := by
      intro y hy β hβ
      obtain ⟨n, hn, hnb, rfl⟩ := csmp3Jg_mem hy
      exact hmean _ (hind n hn hnb) β hβ
    have h1 := hsl (csmp3Jg A₀ L bad) hGd _ (fun y u => mixedsW_nonneg one_pos hN0 _ _ _ _ _)
      hmeanG x hx1 hx2
    set S := ∑ y ∈ csmp3Jg A₀ L bad, ∑ u ∈ Finset.Icc (1 : ℤ) U,
      (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
          (mixedQCS υ hυ CA Lstar hCA hL)) ε N
          (fun _ => mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) u m₁ y x)
        then 0 else mixedsW 1 (P.natDegree + 1) {P.natDegree} 1 N (mixedQD0 q P.natDegree ε N) (costsAlpha mixedZeckA)
          (fun _ => (1 : ℤ)) (y : ℝ) u) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun u _ => by
      split_ifs
      · exact le_rfl
      · exact mixedsW_nonneg one_pos hN0 _ _ _ _ _
    change (Y * U)⁻¹ * S ≤ _
    rcases Nat.eq_zero_or_pos U with hU0 | hU0
    · rw [hU0]; simp only [Nat.cast_zero, mul_zero, inv_zero, zero_mul]; positivity
    have hUr : (0 : ℝ) < U := by exact_mod_cast hU0
    have hYc0 : (0 : ℝ) < Yc := by linarith
    calc (Y * U)⁻¹ * S = ((Yc : ℝ) / Y) * (((Yc : ℝ) * U)⁻¹ * S) := by
          field_simp
      _ ≤ 2 * (Csl * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ)) := by
          have hr : (Yc : ℝ) / Y ≤ 2 := by rw [div_le_iff₀ hY0]; linarith
          have hX0 : 0 ≤ ((Yc : ℝ) * U)⁻¹ * S := by positivity
          calc (Yc : ℝ) / Y * (((Yc : ℝ) * U)⁻¹ * S) ≤ 2 * (((Yc : ℝ) * U)⁻¹ * S) :=
                mul_le_mul_of_nonneg_right hr hX0
            _ ≤ 2 * (Csl * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ)) := by linarith [h1]
      _ ≤ _ := by rw [one_mul]; exact hCsl

end GelfondSarnak.LocalLaws
