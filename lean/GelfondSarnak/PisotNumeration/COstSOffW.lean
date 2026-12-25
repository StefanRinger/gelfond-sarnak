import GelfondSarnak.PisotNumeration.COstSOff
import GelfondSarnak.PisotNumeration.CSmp3PolyMean

/-!
# Ostrowski sampling: test 4 (original offsets), Weyl estimates and the test

Paper, proof of Proposition `c:ostrowski-sampling`: "For each original offset the leading
coefficient is `sA_0(j−j_*)m_g^{s−1}α` of degree `s−1`. At frequencies through `N^{K^3}` the
tests (M), or the direct Diophantine bound in Type I with the extra factor `m_1^{s−1}`, give
the same `y`-Weyl estimate as for (R). Hence every such offset has arc discrepancy `O(N^{−5})`
on the entire `[Y,2Y)`. There are no such offsets when `s = 1`."

* `costsOffC`: the integer `c_s s m_g^{s−1}(j − j_*)`; the leading coefficient of the offset
  `α(R_{gj} − R_{gj_*})` is `c α / B_p`;
* `costs_offset_weyl`: Weyl means of `e(k α Off)` from the separation of the multiples of the
  leading coefficient (`csmp3_poly_mean` in degree `s − 1`);
* `costs_offsep_typeI` (Diophantine bound) and `costs_offsep_typeII` (row independence with the
  row `α m_g^{s−1}` of `ℬ_2`) give that separation;
* `costs_offset_test`: test 4 with `C₁ = 20` from Weyl means `≤ Q^{−6}` through `⌈Q^9⌉`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Polynomial

variable {a : ℕ → ℕ} {A : ℕ}

/-- The integer `c_s s m_g^{s−1}(j − j_*)`. -/
def costsOffC {sh : COstLShape} (pp : COstSPoly sh) (j : Fin sh.nS) : ℤ :=
  pp.cf sh.s * sh.s * pp.mm sh.g₀ ^ (sh.s - 1) * ((pp.jj j : ℤ) - pp.jj sh.jstar)

theorem costs_offP_natDegree {sh : COstLShape} (hs : 2 ≤ sh.s) (pp : COstSPoly sh)
    (j : Fin sh.nS) (c : ℝ) : (C c * costsOffP pp j).natDegree ≤ sh.s - 1 :=
  (natDegree_C_mul_le _ _).trans (csmp3OffP_natDegree hs _ _ _ _ _ _ _)

theorem costs_offP_coeff {sh : COstLShape} (hs : 2 ≤ sh.s) (pp : COstSPoly sh)
    (j : Fin sh.nS) (k : ℤ) :
    (C ((k : ℝ) * alpha a) * costsOffP pp j).coeff (sh.s - 1) =
      ((k * costsOffC pp j : ℤ) : ℝ) * alpha a / pp.Bp := by
  rw [coeff_C_mul, costsOffP, csmp3OffP_coeff hs, costsOffC]
  push_cast
  ring

/-- Paper: c:ostrowski-sampling. Weyl means of the offsets. -/
theorem costs_offset_weyl {s : ℕ} (hs : 2 ≤ s) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 100) :
    ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ N : ℝ, N₁ ≤ N → ∀ {sh : COstLShape} (pp : COstSPoly sh),
      sh.s = s → ∀ (j : Fin sh.nS) (k : ℤ),
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (s - 1).factorial * N ^ (b * ((s - 1 - 1 : ℕ) : ℝ)) →
        N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (((q * k * costsOffC pp j : ℤ) : ℝ) * alpha a / pp.Bp)) →
      ∀ L : ℕ, N ^ (2 : ℝ) ≤ L → ∀ A₀ : ℤ,
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ N ^ (-(b / 2 ^ (s - 1))) := by
  obtain ⟨N₁, hN₁, hmean⟩ := csmp3_poly_mean (s' := s - 1) (by omega) hb0 hb1
  refine ⟨N₁, hN₁, fun N hN sh pp hsh j k hsep L hL A₀ => ?_⟩
  subst hsh
  have hs' : 2 ≤ sh.s := hs
  have h := hmean N hN (C ((k : ℝ) * alpha a) * costsOffP pp j) (costs_offP_natDegree hs' pp j _)
    (fun q hq hqN => by
      rw [costs_offP_coeff hs' pp j k]
      have := hsep q hq hqN
      refine le_trans this (le_of_eq ?_)
      congr 1
      push_cast; ring) L hL A₀
  refine le_trans (le_of_eq ?_) h
  congr 2
  funext n
  congr 1
  rw [eval_mul, eval_C]
  ring

/-- Paper: c:ostrowski-sampling. The separation in Type I from the Diophantine bound. -/
theorem costs_offsep_typeI (hb : Bounded a A) {N : ℝ} (hN1 : 1 ≤ N) {B : ℕ} (hB : B ≠ 0)
    {c : ℤ} (hc : c ≠ 0) {X : ℝ} (hcX : 4 * ((A : ℝ) + 1) * B * X * |(c : ℝ)| ≤ N ^ (1 / 2 : ℝ))
    (q : ℕ) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) :
    N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (((q * c : ℤ) : ℝ) * alpha a / B) := by
  have hN0 : 0 < N := by linarith
  have hqc : (q : ℤ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hc
  have h := costs_alpha_circ hb hB _ hqc
  refine le_trans ?_ h
  have hB0 : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hpos : 0 < |(((q : ℤ) * c : ℤ) : ℝ)| := by rw [abs_pos]; exact_mod_cast hqc
  have hsz : |(((q : ℤ) * c : ℤ) : ℝ)| ≤ X * |(c : ℝ)| := by
    push_cast
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hqX (abs_nonneg _)
  have hhalf : N ^ (-(1 / 2 : ℝ)) * N ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hN0]; norm_num
  rw [le_div_iff₀ (by positivity)]
  have h1 : 4 * ((A : ℝ) + 1) * B * |(((q : ℤ) * c : ℤ) : ℝ)| ≤ N ^ (1 / 2 : ℝ) := by
    refine le_trans ?_ hcX
    have : 0 ≤ 4 * ((A : ℝ) + 1) * B := by positivity
    nlinarith
  have h2 : 0 ≤ N ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

/-- The row `α m_1^{s−1}` of `ℬ_2`. -/
def costsRowTop (s : ℕ) (hs : 2 ≤ s) : CSampRowIdx 2 1 s (Finset.Icc 1 s) :=
  ⟨(1, 0, ⟨s - 1, by omega⟩, ⟨0, by omega⟩), by
    refine ⟨Finset.mem_Icc.mpr ⟨by simp; omega, by simp⟩, by simp; omega⟩⟩

/-- Paper: c:ostrowski-sampling. The separation in Type II from the row independence. -/
theorem costs_offsep_typeII {s : ℕ} (hs : 2 ≤ s) {N : ℝ} {K : ℕ} (mm : Fin 2 → ℤ) (y₀ : ℝ)
    (hind : CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha a) mm N K y₀) (c : ℤ)
    (hc : c ≠ 0) (hcN : |(c : ℝ)| ≤ N ^ ((K : ℝ) ^ 2)) {B : ℕ} (hB : B ≠ 0) :
    N ^ (-((K : ℝ) ^ 4)) / B ≤ circleNorm (((c * mm 1 ^ (s - 1) : ℤ) : ℝ) * alpha a / B) := by
  classical
  set R₀ := costsRowTop s hs
  set f : CSampRowIdx 2 1 s (Finset.Icc 1 s) → ℤ := fun R => if R = R₀ then c else 0 with hf
  have hf0 : f ≠ 0 := by
    intro h
    have := congrFun h R₀
    simp [hf] at this
    exact hc this
  have hfb : ∀ R, |(f R : ℝ)| ≤ N ^ ((K : ℝ) ^ 2) := by
    intro R
    simp only [hf]
    split_ifs
    · exact hcN
    · simp only [Int.cast_zero, abs_zero]; exact (abs_nonneg _).trans hcN
  have h := hind f hf0 hfb
  have hsum : ∑ R, (f R : ℝ) * csampRowValue (costsAlpha a) mm R y₀ =
      ((c * mm 1 ^ (s - 1) : ℤ) : ℝ) * alpha a := by
    rw [Finset.sum_eq_single R₀ (fun R _ hR => by simp [hf, hR]) (fun h => absurd
      (Finset.mem_univ _) h)]
    simp only [hf, if_pos rfl, csampRowValue, R₀, costsRowTop, CSampRowIdx.coord,
      CSampRowIdx.grp, CSampRowIdx.pw, CSampRowIdx.deg, costsAlpha]
    push_cast
    ring
  rw [hsum] at h
  have hB0 : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hle := circleNorm_nat_mul_le B (((c * mm 1 ^ (s - 1) : ℤ) : ℝ) * alpha a / B)
  rw [mul_div_cancel₀ _ hB0.ne'] at hle
  rw [div_le_iff₀ hB0]
  linarith

/-- Paper: c:ostrowski-sampling, test 4 for the sampled data, from Weyl means `≤ Q^{−6}`
through `⌈Q^9⌉` on the full interval `[A₀, A₀ + L)`. -/
theorem costs_offset_test {sh : COstLShape} {ε N : ℝ} (pp : COstSPoly sh) (Jg : Finset ℤ)
    (U : ℕ) {Y : ℝ} (hY : 0 < Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    (hwm : ∀ y ∈ Jg, cupRealMean U (w y) ≤ 2) (A₀ : ℤ) (L : ℕ) (hL : 0 < L)
    (hLY : (L : ℝ) ≤ Y) (hJ : ∀ y ∈ Jg, A₀ ≤ y ∧ y < A₀ + L) (hQ4 : 4 ≤ costlQ ε N)
    (hMY : (⌊N ^ 2⌋₊ : ℝ) ≤ Y * costlQ ε N ^ (-3 : ℝ)) (hC₁ : 20 ≤ sh.C₁)
    (hW : ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
      ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
        (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ)) :
    ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      costlOffsetMass a sh N (costsData a pp Jg U Y hY.le w hw) j b ℓ ≤
        sh.C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ)) := by
  intro j hj b ℓ hℓ0 hℓ1
  set Q := costlQ ε N with hQ
  have hQ0 : 0 < Q := by linarith
  set ρ : ℝ := Q ^ (-3 : ℝ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hQ3 : Q ^ (-3 : ℝ) * Q ^ (3 : ℝ) = 1 := by rw [← Real.rpow_add hQ0]; norm_num
  have hQ3' : (1 : ℝ) ≤ Q ^ (3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h64 : (64 : ℝ) ≤ Q ^ (3 : ℝ) := by
    have : (4 : ℝ) ^ (3 : ℝ) ≤ Q ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hQ4 (by norm_num)
    have e : (4 : ℝ) ^ (3 : ℝ) = 64 := by norm_num
    linarith
  have hρ4 : ρ ≤ 1 / 4 := by
    have : ρ * 64 ≤ ρ * Q ^ (3 : ℝ) := mul_le_mul_of_nonneg_left h64 hρ0.le
    rw [hQ3] at this; linarith
  set Hn : ℕ := ⌈Q ^ (9 : ℝ)⌉₊ with hHn
  have hQ9 : Q ^ (9 : ℝ) ≤ (Hn : ℝ) := Nat.le_ceil _
  have hHn1 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.mpr (by rw [hHn]; positivity)
  set E : ℝ := Q ^ (-6 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hEρ : E = ρ * ρ := by rw [hE, hρ, ← Real.rpow_add hQ0]; norm_num
  have hcnt := costs_arc_count hL A₀ (fun z : ℤ => alpha a * (costsOffP pp j).eval (z : ℝ))
    hρ0 hρ4 Hn hHn1 hE0 (hW j hj) b ℓ hℓ0
  have hdom := costs_offset_dom (a := a) N pp Jg U hY w hw hwm A₀ L hJ j b ℓ
  -- the bracket
  have hinv : 1 / (ρ * Hn) ≤ E := by
    rw [div_le_iff₀ (by positivity)]
    have : ρ * Q ^ (9 : ℝ) ≤ ρ * Hn := mul_le_mul_of_nonneg_left hQ9 hρ0.le
    have e1 : E * (ρ * Q ^ (9 : ℝ)) = 1 := by
      rw [hE, hρ, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num
    nlinarith
  have hEsmall : E ≤ ρ / 64 := by
    rw [hEρ]
    have : ρ * ρ * 64 ≤ ρ * (ρ * Q ^ (3 : ℝ)) := by nlinarith
    rw [hQ3] at this
    linarith
  have hbr : 2 * ρ + E + 1 / (ρ * Hn) ≤ 3 * ρ := by linarith
  have hlr : ℓ / ρ * ρ = ℓ := div_mul_cancel₀ _ hρ0.ne'
  have hcnt' : (((Finset.range L).filter (fun n : ℕ => Int.fract (alpha a *
      (costsOffP pp j).eval ((A₀ + n : ℤ) : ℝ) - b) < ℓ)).card : ℝ) ≤ 6 * L * (ℓ + ρ) := by
    refine hcnt.trans ?_
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    calc (ℓ / ρ + 1) * (2 * L * (2 * ρ + E + 1 / (ρ * Hn)))
        ≤ (ℓ / ρ + 1) * (2 * L * (3 * ρ)) := by gcongr
      _ = 6 * L * (ℓ / ρ * ρ + ρ) := by ring
      _ = 6 * L * (ℓ + ρ) := by rw [hlr]
  refine hdom.trans ?_
  have hYi : 0 < Y⁻¹ := inv_pos.mpr hY
  have h1 : 2 * (((Finset.range L).filter (fun n : ℕ => Int.fract (alpha a *
      (costsOffP pp j).eval ((A₀ + n : ℤ) : ℝ) - b) < ℓ)).card : ℝ) / Y ≤ 12 * (ℓ + ρ) := by
    rw [div_le_iff₀ hY]
    have : 6 * (L : ℝ) * (ℓ + ρ) ≤ 6 * Y * (ℓ + ρ) := by gcongr
    linarith
  have h2 : 2 * (⌊N ^ 2⌋₊ : ℝ) / Y ≤ 2 * ρ := by
    rw [div_le_iff₀ hY]; linarith
  have hC0 : 0 ≤ ℓ + ρ := by linarith
  nlinarith

end GelfondSarnak.PisotNumeration.COst
