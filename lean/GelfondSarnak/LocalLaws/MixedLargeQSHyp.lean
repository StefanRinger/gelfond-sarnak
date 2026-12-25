import GelfondSarnak.LocalLaws.MixedLargeQSBad
import GelfondSarnak.LocalLaws.MixedLargeQSAffZ
import GelfondSarnak.PisotNumeration.CSmp2Near
import GelfondSarnak.LocalLaws.MixedLargeQLocE

/-!
# Mixed character bounds, case Q: the tests on the data measure

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, case Q: the pieces of
`MixedLocalHypQ` for the data measure `mixedQDataOf` of the weighted translation with all rows
constrained (`s' = s + 1`, `lset ⊆ [1, s]`, see `MixedLargeQSTrans`).

* `mixedQ_mean_rat`: eq. `cllt:jointweight` with rational `β` (denominator dividing `M_b`) at a
  point of row independence, from `mixedWeightMean_holds` (no reserved coefficients);
* `mixedQ_near_typeI`, `mixedQ_near_typeII`: on the support of the weight, every bracket of the
  affine expansion is close to an integer (copies of `PisotNumeration.csmp2_near_typeI/II` for
  `s' = s + 1`, where no row is reserved);
* `mixedQ_zeck_of_near`: the Zeckendorf affine relation `‖φ(P_{i0}(z + dt) − P_{i0}(z))‖` from
  the brackets (`φ = 1 + α`, `α = 1/φ`);
* `mixedQ_slope_of`: the slope field from a bound on the failure weight at every `x`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## The weight mean with rational frequency -/

set_option maxHeartbeats 1000000 in
/-- Paper: eq. `cllt:jointweight` for the weight `mixedsW` at a point of row independence,
rational `β` with denominator dividing `M_b`: `𝔼_{u∈[U]} 𝒲(y,u) e(uβ) = 1_{β∈ℤ} + O(N^{-20K})`
(copy of `mixeds_mean` with `β` and without reserved coefficients). -/
theorem mixedQ_mean_rat (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g 1 s lset α mm N (mixedK r s) y →
      ∀ D₀ : ℕ, 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
      ∀ Mb : ℕ, 1 ≤ Mb → (Mb : ℝ) ≤ N ^ ((s + 2 : ℕ) : ℝ) →
      ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U →
      ∀ β : ℚ, (β * Mb).den = 1 →
        ‖intervalMean 1 U (fun u => (mixedsW g s lset 1 N D₀ α mm y u : ℂ) *
            eR ((u : ℝ) * β)) - (if β.den = 1 then 1 else 0)‖ ≤
          N ^ (-(20 * (mixedK r s : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := mixedWeightMean_holds r s hs
  refine ⟨max N₀ 1, fun N hN' g hg lset α mm y hind D₀ hD1 hD Mb hM1 hM U hU β hβ => ?_⟩
  have hN : N₀ ≤ N := le_of_max_le_left hN'
  have hN1 : (1 : ℝ) ≤ N := le_of_max_le_right hN'
  have hrow := csamp_rowIndep_sum _ hind
  have hcard : Fintype.card (CSampConstr g 1 s lset) + Fintype.card (CSampResv g 1 s lset) ≤
      2 * (s + 1) ^ 2 := by
    have h1 : Fintype.card (CSampConstr g 1 s lset) + Fintype.card (CSampResv g 1 s lset) =
        Fintype.card (CSampRowIdx g 1 s lset) := by
      rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]
    rw [h1]
    refine csamp_card_rows_le.trans ?_
    have : g * 1 ≤ 2 := by omega
    exact Nat.mul_le_mul_right _ this
  have h := hN₀ N hN (CSampConstr g 1 s lset) (CSampResv g 1 s lset) hcard
    (csampConstrOrder (g := g) (r := 1) (s := s) (lset := lset))
    (fun R => ⟨csampRowOrder_pos R.1, csampRowOrder_le R.1⟩)
    (csampConstrValue α mm y) (fun R => csampRowValue α mm R.1 y) hrow D₀ Mb hD1 hD hM1 hM
    U hU 1 (Or.inl rfl) β hβ 0 (fun _ => by
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
      exact Real.rpow_nonneg (by linarith) _)
  have e1 : (if β.den = 1 ∧ (0 : CSampResv g 1 s lset → ℤ) = 0 then (1 : ℂ) else 0) =
      if β.den = 1 then 1 else 0 := by simp
  rw [e1] at h
  refine le_trans (le_of_eq ?_) h
  congr 3
  funext u
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  unfold mixedsW csampRowWeight
  rw [mixeds_weight_bridge 1 N s _ _ D₀ hD1 u]

/-! ## The brackets on the support of the weight -/

/-- Paper: `cllt:mixed-tests`, case Q, Type I (copy of `PisotNumeration.csmp2_near_typeI` for
`s' = s + 1`, `lset = {s}`, where no row is reserved). -/
theorem mixedQ_near_typeI {s : ℕ} {N : ℝ} (hN : 1 ≤ N) (A : ℕ) (α : Fin 1 → ℝ)
    (m : ℤ) (hm : m ≠ 0) (y u : ℤ)
    (hW : csampRowWeight 1 1 (s + 1) {s} 1 N A α (fun _ => (1 : ℤ)) (y : ℝ) u ≠ 0) :
    ∀ p ∈ csmp2Ix s, p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ c,
        circleNorm (csmp2Br α m y u p c) ≤
          |(m : ℝ)| ^ s * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))) := by
  intro p hp h1 h2 h3 c
  have hN0 : 0 < N := by linarith
  have hl : p.1 ≤ s := by
    simp only [csmp2Ix, mem_product, mem_range] at hp; omega
  let R : CSampRowIdx 1 1 (s + 1) {s} :=
    ⟨(0, c, ⟨s, by omega⟩, ⟨p.2.2.2, by omega⟩), Finset.mem_singleton.mpr rfl, by simp; omega⟩
  have hnr : ¬ CSampReservedRow R := by
    rintro ⟨ha, -⟩
    change s = s + 1 at ha
    omega
  have hord : csampConstrOrder (⟨R, hnr⟩ : CSampConstr 1 1 (s + 1) {s}) = s - p.2.2.2 := rfl
  have h := csamp_rowWeight_support hN0 A α (fun _ => (1 : ℤ)) (y : ℝ) u hW ⟨R, hnr⟩
    (p.2.1 + 1) (by omega) (by rw [hord]; omega)
  rw [hord] at h
  have hbr : csmp2Br α m y u p c = ((m ^ (p.2.2.1 + p.2.1 + 1) : ℤ) : ℝ) *
      (csampConstrValue α (fun _ => (1 : ℤ)) (y : ℝ) ⟨R, hnr⟩ * ((u : ℤ) : ℝ) ^ (p.2.1 + 1)) := by
    simp only [csmp2Br, csampConstrValue, csampRowValue, R, CSampRowIdx.coord,
      CSampRowIdx.pw, CSampRowIdx.deg]
    push_cast
    ring
  rw [hbr]
  refine (csamp_circleNorm_intMul _ _).trans ?_
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  have hpow : |((m ^ (p.2.2.1 + p.2.1 + 1) : ℤ) : ℝ)| ≤ |(m : ℝ)| ^ s := by
    rw [Int.cast_pow, abs_pow]
    exact pow_le_pow_right₀ hm1 (by omega)
  have hexp : N ^ (-((A : ℝ) * ((s - p.2.2.2 : ℕ) : ℝ))) ≤
      N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    have : ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ) ≤ ((s - p.2.2.2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p.2.2.1 + p.2.1 + 1 - p.2.2.2 ≤ s - p.2.2.2)
    have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    nlinarith
  exact mul_le_mul hpow (h.le.trans hexp) (circleNorm_nonneg _) (by positivity)

/-- Paper: `cllt:mixed-tests`, case Q, Type II (copy of `PisotNumeration.csmp2_near_typeII` for
`s' = s + 1`, `lset = [1, s]`, where no row is reserved). -/
theorem mixedQ_near_typeII {g s : ℕ} {N : ℝ} (hN : 0 < N) (A : ℕ) (α : Fin 1 → ℝ)
    (mm : Fin g → ℤ) (y u : ℤ)
    (hW : csampRowWeight g 1 (s + 1) (Finset.Icc 1 s) 1 N A α mm (y : ℝ) u ≠ 0) (i : Fin g) :
    ∀ p ∈ csmp2Ix s, p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ c,
        circleNorm (csmp2Br α (mm i) y u p c) ≤
          1 * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))) := by
  intro p hp h1 h2 h3 c
  have hl : p.1 ≤ s := by
    simp only [csmp2Ix, mem_product, mem_range] at hp; omega
  let R : CSampRowIdx g 1 (s + 1) (Finset.Icc 1 s) :=
    ⟨(i, c, ⟨p.2.2.1 + p.2.1 + 1, by omega⟩, ⟨p.2.2.2, by omega⟩),
      Finset.mem_Icc.mpr ⟨by simp, by simp; omega⟩, by simp; omega⟩
  have hnr : ¬ CSampReservedRow R := by
    rintro ⟨ha, -⟩
    change p.2.2.1 + p.2.1 + 1 = s + 1 at ha
    omega
  have hord : csampConstrOrder (⟨R, hnr⟩ : CSampConstr g 1 (s + 1) (Finset.Icc 1 s)) =
      p.2.2.1 + p.2.1 + 1 - p.2.2.2 := rfl
  have h := csamp_rowWeight_support hN A α mm (y : ℝ) u hW ⟨R, hnr⟩ (p.2.1 + 1) (by omega)
    (by rw [hord]; omega)
  rw [hord] at h
  rw [one_mul]
  refine le_of_lt (lt_of_eq_of_lt ?_ h)
  congr 1
  simp only [csmp2Br, csampConstrValue, csampRowValue, R, CSampRowIdx.coord, CSampRowIdx.grp,
    CSampRowIdx.pw, CSampRowIdx.deg]
  ring_nf

/-! ## The Zeckendorf affine relation -/

/-- `P_{i0}(w) = P(m(y + w)) = B_p^{-1} ∑ a_l (m(y + w))^l`. -/
theorem mixedQPoly_eval_R (P : Polynomial ℚ) (m y : ℤ) (w : ℝ) :
    (mixedQPoly P m y).eval w =
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((m : ℝ) * ((y : ℝ) + w) + ((0 : ℤ) : ℝ)) := by
  rw [mixedQPoly_eval, csmp4_eval_eq]
  congr 1
  push_cast
  ring

/-- Paper: `cllt:mixed-tests`, case Q, the Zeckendorf affine relation: with all brackets of the
affine expansion `Mf N^{-A o}`-close to integers (`A ≥ 3`) and the step `d = B_p D₀ u`,
`‖φ(P_{i0}(z + dt) − P_{i0}(z))‖ ≤ (s+1)^4 C_a 48^s M_f N^{1−A}` (`φ = 1 + α`). -/
theorem mixedQ_zeck_of_near (P : Polynomial ℚ) {Ca Mf N T : ℝ} {A : ℕ} (hA : 3 ≤ A)
    (hN : 1 ≤ N) (hT : T ≤ N) (hBp : ((csmp4Bp P * 1 : ℕ) : ℝ) ≤ N ^ 2)
    (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca) (hMf : 0 ≤ Mf)
    (m y : ℤ) (D₀ u : ℕ)
    (hnear : ∀ p ∈ csmp2Ix P.natDegree, p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ c,
        circleNorm (csmp2Br (costsAlpha mixedZeckA) m y ((D₀ : ℤ) * u) p c) ≤
          Mf * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))))
    (z t : ℤ) (hz : |(z : ℝ)| ≤ 2 * N ^ 2) (ht : |(t : ℝ)| ≤ 3 * T) :
    distZ (mixedPhi * ((mixedQPoly P m y).eval ((z : ℝ) + ((csmp4Bp P * D₀ * u : ℕ) : ℝ) * t) -
        (mixedQPoly P m y).eval (z : ℝ))) ≤
      ((P.natDegree : ℝ) + 1) ^ 4 * (Ca * 48 ^ P.natDegree * 1 ^ P.natDegree * 1 * Mf *
        N ^ (1 - (A : ℝ))) := by
  have hBp0 : csmp4Bp P ≠ 0 := (csmp4Bp_pos P).ne'
  have hcore := mixedQ_affine_core_full (d := 1) P.natDegree (csmp4A P) hBp0 1
    (costsAlpha mixedZeckA) (fun _ _ => 1) (fun _ => 1) (fun _ => mixedPhi) (fun _ => by
      simp only [Nat.cast_one, one_mul, Int.cast_one, Fin.sum_univ_one, costsAlpha,
        mixedZeckA_alpha]
      ring) m 0 y z ((D₀ : ℤ) * u) t 0
  have hbound := mixedQ_affine_bound_full P.natDegree (csmp4A P) (csmp4Bp P) 1
    (costsAlpha mixedZeckA) (fun _ _ => (1 : ℤ)) m 0 y z ((D₀ : ℤ) * u) t (0 : Fin 1)
    (J := 1) (Wb := 1) hA hN hz ht hT hBp le_rfl (by simp) hCa (by simp) hMf hnear
  rw [mixedQ_distZ_eq]
  refine le_trans (le_of_eq ?_) (hcore.trans hbound)
  rw [mixedQPoly_eval_R, mixedQPoly_eval_R, mul_comm]
  congr 3
  push_cast
  ring

/-! ## The slope field -/

theorem mixedQ_sum_Icc_int (U : ℕ) (f : ℤ → ℝ) :
    ∑ u ∈ Finset.Icc (1 : ℤ) U, f u = ∑ u ∈ Finset.Icc 1 U, f (u : ℤ) := by
  refine Finset.sum_nbij' (fun u : ℤ => u.toNat) (fun u : ℕ => (u : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_Icc] at hu ⊢
    omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu ⊢
    omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    exact Int.toNat_of_nonneg (by omega)
  · intro u _
    exact Int.toNat_natCast u
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    rw [Int.toNat_of_nonneg (by omega)]

section slope

variable {sh : MixedQShape} (pp : MixedQSPoly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
  (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)

open Classical in
/-- Paper: `cllt:mixed-tests`, case Q: the slope field of `MixedLocalHypQ` for the data measure
`mixedQDataOf`, from a bound `B` on the normalized failure weight at every outer variable `x`. -/
theorem mixedQ_slope_of (ε N B : ℝ)
    (hB : ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) →
      ((Y : ℝ) * U)⁻¹ * ∑ y ∈ Jg, ∑ u ∈ Finset.Icc (1 : ℤ) U,
        (if MixedQSlopeTests sh ε N (fun i => mixedQOmega pp.P pp.B₀ pp.D₀ u (pp.mm i) y x)
          then 0 else w y u) ≤ B) (hB0 : 0 ≤ B) :
    ∃ bad : Finset (Fin (mixedQDataOf pp Jg U Y hY w hw).count × ℤ),
      mixedQEventMass (mixedQDataOf pp Jg U Y hY w hw) N bad ≤ B ∧
      ∀ ι, 0 < (mixedQDataOf pp Jg U Y hY w hw).mass ι → ∀ x : ℤ, 1 ≤ x →
        x ≤ (⌊N ^ 2⌋₊ : ℤ) → (ι, x) ∉ bad →
        MixedQSlopeTests sh ε N (((mixedQDataOf pp Jg U Y hY w hw).datum ι).slope x) := by
  set D := mixedQDataOf pp Jg U Y hY w hw with hD
  set bad : Finset (Fin D.count × ℤ) := (Finset.univ ×ˢ Finset.Icc (1 : ℤ) (⌊N ^ 2⌋₊ : ℤ)).filter
    (fun p => ¬ MixedQSlopeTests sh ε N ((D.datum p.1).slope p.2)) with hbad
  refine ⟨bad, ?_, fun ι _ x hx1 hx2 hnb => ?_⟩
  · unfold mixedQEventMass cupRealMean
    set M := ⌊N ^ 2⌋₊ with hM
    have hper : ∀ n ∈ Finset.Icc 1 M, ∑ ι, D.mass ι *
        (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0) ≤ B := by
      intro n hn
      have hnI : (n : ℤ) ∈ Finset.Icc (1 : ℤ) (M : ℤ) := by
        rw [Finset.mem_Icc] at hn ⊢; exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
      set G : ℤ × ℕ → ℝ := fun p => if MixedQSlopeTests sh ε N
        (fun i => mixedQOmega pp.P pp.B₀ pp.D₀ (p.2 : ℤ) (pp.mm i) p.1 n) then 0 else 1 with hGd
      have hG : ∀ ι, (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0) = G (csmp2Atom Jg U ι).1 := by
        intro ι
        have e1 : ((ι, (n : ℤ)) ∈ bad) ↔
            ¬ MixedQSlopeTests sh ε N ((D.datum ι).slope (n : ℤ)) := by
          rw [hbad, Finset.mem_filter, Finset.mem_product]
          exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, hnI⟩, h⟩⟩
        simp only [hGd]
        by_cases ht : MixedQSlopeTests sh ε N ((D.datum ι).slope (n : ℤ))
        · have ht' : MixedQSlopeTests sh ε N (fun i => mixedQOmega pp.P pp.B₀ pp.D₀
              (((csmp2Atom Jg U ι).1.2 : ℕ) : ℤ) (pp.mm i) (csmp2Atom Jg U ι).1.1 n) := ht
          rw [if_neg (fun h => (e1.mp h) ht), if_pos ht']
        · have ht' : ¬ MixedQSlopeTests sh ε N (fun i => mixedQOmega pp.P pp.B₀ pp.D₀
              (((csmp2Atom Jg U ι).1.2 : ℕ) : ℤ) (pp.mm i) (csmp2Atom Jg U ι).1.1 n) := ht
          rw [if_pos (e1.mpr ht), if_neg ht']
      rw [show (∑ ι, D.mass ι * (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0)) =
          ∑ ι, D.mass ι * G (csmp2Atom Jg U ι).1 from
        Finset.sum_congr rfl fun ι _ => by rw [hG ι]]
      refine le_trans (le_of_eq ((mixedQ_data_sum_real pp Jg U Y hY w hw G).trans ?_)) (hB n (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        (by exact_mod_cast (Finset.mem_Icc.mp hn).2))
      unfold cupRealMean
      have hy : ∀ y : ℤ, (U : ℝ)⁻¹ * ∑ u ∈ Finset.Icc 1 U, w y (u : ℤ) * G (y, (u : ℤ).toNat) =
          (U : ℝ)⁻¹ * ∑ u ∈ Finset.Icc (1 : ℤ) U, (if MixedQSlopeTests sh ε N
            (fun i => mixedQOmega pp.P pp.B₀ pp.D₀ u (pp.mm i) y n) then 0 else w y u) := by
        intro y
        rw [mixedQ_sum_Icc_int]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [hGd, Int.toNat_natCast]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.mul_sum, mul_inv]
      ring
    have hM0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    calc ∑ ι, D.mass ι * ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M,
          (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0))
        = (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, ∑ ι, D.mass ι *
            (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0) := by
          have h1 : ∀ ι, D.mass ι * ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M,
              (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0)) = ∑ n ∈ Finset.Icc 1 M,
                (M : ℝ)⁻¹ * (D.mass ι * (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0)) := by
            intro ι
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
          rw [Finset.sum_congr rfl fun ι _ => h1 ι, Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]
      _ ≤ (M : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 M, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) hM0
      _ ≤ B := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos M with h0 | h0
          · rw [h0]; simp only [Nat.cast_zero, inv_zero, zero_mul]; exact hB0
          · have : (M + 1 - 1 : ℕ) = M := by omega
            rw [this, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0.ne'), one_mul]
  · have hx : x ∈ Finset.Icc (1 : ℤ) (⌊N ^ 2⌋₊ : ℤ) := Finset.mem_Icc.mpr ⟨hx1, hx2⟩
    by_contra hc
    exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, hc⟩)

end slope

end GelfondSarnak.LocalLaws
