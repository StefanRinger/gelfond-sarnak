import GelfondSarnak.PisotNumeration.CXFtuBlock
import GelfondSarnak.PisotNumeration.CXFtuRuns
import GelfondSarnak.PisotNumeration.CXFtuTbl
import GelfondSarnak.PisotNumeration.CXFtuResetStmt
import GelfondSarnak.PisotNumeration.CFOrbOrbit
import GelfondSarnak.PisotNumeration.CNegTCell
import GelfondSarnak.PisotNumeration.CXFtuDeep

/-!
# Numerical choices of the quantitative table law

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"Choose `J` per dyadic block `[Y, 2Y)`: `Y^s ρ^{JW} ≈ Y^{δ'}`" (`cxftu_J_choice`), and the small
facts used by the assembly.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- Paper: c:full-automata (quantitative evaluation): the depth `K = JW` of the deep band on a
dyadic block, with `Y^δ ≤ ρ^{JW} Y^s ≤ Y^{2δ}`. -/
theorem cxftu_J_choice {ρ Y δ : ℝ} {s W : ℕ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hY : 1 < Y)
    (hW : 1 ≤ W) (hstep : Y ^ (-δ) ≤ ρ ^ W) (hfirst : Y ^ δ ≤ ρ ^ W * Y ^ s) :
    ∃ J : ℕ, 1 ≤ J ∧ Y ^ δ ≤ ρ ^ (J * W) * Y ^ s ∧ ρ ^ (J * W) * Y ^ s ≤ Y ^ (2 * δ) := by
  classical
  have hY0 : 0 < Y := by linarith
  have hYs : 0 < Y ^ s := pow_pos hY0 s
  have hYδ : 0 < Y ^ δ := Real.rpow_pos_of_pos hY0 δ
  have hρW1 : ρ ^ W < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hex : ∃ J : ℕ, ρ ^ ((J + 1) * W) * Y ^ s < Y ^ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hYδ hYs) hρW1
    refine ⟨n, ?_⟩
    have h1 : ρ ^ ((n + 1) * W) ≤ (ρ ^ W) ^ n := by
      rw [← pow_mul, mul_comm W n]
      exact pow_le_pow_of_le_one hρ0.le hρ1.le (by nlinarith)
    calc ρ ^ ((n + 1) * W) * Y ^ s ≤ (ρ ^ W) ^ n * Y ^ s :=
          mul_le_mul_of_nonneg_right h1 hYs.le
      _ < Y ^ δ / Y ^ s * Y ^ s := mul_lt_mul_of_pos_right hn hYs
      _ = Y ^ δ := div_mul_cancel₀ _ hYs.ne'
  set J := Nat.find hex with hJ
  have hJspec : ρ ^ ((J + 1) * W) * Y ^ s < Y ^ δ := Nat.find_spec hex
  have hJ1 : 1 ≤ J := by
    by_contra h
    push Not at h
    have h0 : J = 0 := by omega
    rw [h0] at hJspec
    simp only [zero_add, one_mul] at hJspec
    linarith
  have hJmin : Y ^ δ ≤ ρ ^ (J * W) * Y ^ s := by
    have := Nat.find_min hex (show J - 1 < J by omega)
    push Not at this
    rwa [Nat.sub_add_cancel hJ1] at this
  refine ⟨J, hJ1, hJmin, ?_⟩
  have e : ρ ^ ((J + 1) * W) = ρ ^ (J * W) * ρ ^ W := by rw [← pow_add]; ring_nf
  rw [e] at hJspec
  have hρW : 0 < ρ ^ W := pow_pos hρ0 W
  have h1 : ρ ^ (J * W) * Y ^ s < Y ^ δ / ρ ^ W := by
    rw [lt_div_iff₀ hρW]; linarith
  have h2 : Y ^ δ / ρ ^ W ≤ Y ^ δ * Y ^ δ := by
    rw [div_le_iff₀ hρW]
    have : Y ^ δ * Y ^ (-δ) = 1 := by rw [← Real.rpow_add hY0]; simp
    nlinarith
  have h3 : Y ^ δ * Y ^ δ = Y ^ (2 * δ) := by rw [← Real.rpow_add hY0]; ring_nf
  linarith

/-- The trivial bound and the large-`X` regime. -/
theorem cxftu_small_X {X X₂ η C : ℝ} (hX : 2 ≤ X) (hη : 0 ≤ η) (hXX : X < X₂)
    {S : ℝ} (hS : S ≤ X) : S ≤ max C (X₂ ^ η) * X ^ (1 - η) := by
  have hX0 : 0 < X := by linarith
  have hpow : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
  calc S ≤ X := hS
    _ = X ^ η * X ^ (1 - η) := by rw [← Real.rpow_add hX0, add_sub_cancel, Real.rpow_one]
    _ ≤ X₂ ^ η * X ^ (1 - η) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow

/-- `H^{-c} ≤ X^{-cε/2}` and its variants for `X^{ε/2} ≤ H`. -/
theorem cxftu_mul_neg {X H ε c : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) (hH : X ^ (ε / 2) ≤ H) :
    X * H ^ (-c) ≤ X ^ (1 - c * ε / 2) := by
  have hX0 : 0 < X := by linarith
  calc X * H ^ (-c) ≤ X * X ^ (-(c * ε / 2)) :=
        mul_le_mul_of_nonneg_left (cfOrb_neg_rpow_le hX hc hH) hX0.le
    _ = X ^ (1 - c * ε / 2) := cfOrb_mul_rpow_neg hX0

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:full-automata (quantitative evaluation): the deep depth `K = JW` of a block and
its consequences: `Y^δ ≤ ρ^{JW}Y^s ≤ Y^{2δ}`, `Y^δ ≤ ρ^{(J−1)W}Y^s ≤ Y^{4δ}`, the deep band lies
above the central band, and the first entry lies below the deep band for `v ≳ Y^s`
(`cnegS_entry_ge`). -/
theorem cxftu_depth (hP : IsPisot β) (hd : 2 ≤ dimP β) {Y δ k0 : ℝ} {s w L A₄ : ℕ}
    (hY : 1 < Y) (hs : 1 ≤ s) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hw : 1 ≤ w)
    (hρw : Y ^ (-δ) ≤ csampRho β ^ w)
    (hA : Y ^ (-(1 / 2 : ℝ)) < csampRho β ^ ((A₄ + 1) * w + L))
    (hE : 2 * (⌊β⌋₊ / (1 - csampRho β)) < k0 * csampRho β ^ (w + L) * Y ^ δ) (hk0 : 0 < k0) :
    ∃ J : ℕ, 1 ≤ J ∧ Y ^ δ ≤ csampRho β ^ (J * w) * Y ^ s ∧
      csampRho β ^ (J * w) * Y ^ s ≤ Y ^ (2 * δ) ∧
      Y ^ δ ≤ csampRho β ^ ((J - 1) * w) * Y ^ s ∧
      csampRho β ^ ((J - 1) * w) * Y ^ s ≤ Y ^ (4 * δ) ∧
      (A₄ + 1) * w + L ≤ J * w ∧
      ∀ v : ℕ, k0 * Y ^ s ≤ (v : ℝ) → J * w + w + L ≤ ccharEntryIndex β (v : ℝ) := by
  set ρ := csampRho β with hρdef
  have hρ0 : 0 < ρ := csep_rho_pos hP hd
  have hρ1 : ρ < 1 := csep_rho_lt_one hP hd
  have hY0 : 0 < Y := by linarith
  have hYs : Y ^ s = Y ^ (s : ℝ) := (Real.rpow_natCast Y s).symm
  have hfirst : Y ^ δ ≤ ρ ^ w * Y ^ s := by
    have h1 : Y ^ (-δ) * Y ^ (s : ℝ) = Y ^ ((s : ℝ) - δ) := by
      rw [← Real.rpow_add hY0]; ring_nf
    have h2 : Y ^ δ ≤ Y ^ ((s : ℝ) - δ) := by
      refine Real.rpow_le_rpow_of_exponent_le hY.le ?_
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    rw [hYs]
    calc Y ^ δ ≤ Y ^ (-δ) * Y ^ (s : ℝ) := h1 ▸ h2
      _ ≤ ρ ^ w * Y ^ (s : ℝ) := mul_le_mul_of_nonneg_right hρw (by positivity)
  obtain ⟨J, hJ1, hJlo, hJhi⟩ := cxftu_J_choice hρ0 hρ1 hY hw hρw hfirst
  have hρw0 : 0 < ρ ^ w := pow_pos hρ0 w
  have hsplit : ρ ^ (J * w) = ρ ^ ((J - 1) * w) * ρ ^ w := by
    rw [← pow_add]; congr 1
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hle : ρ ^ (J * w) ≤ ρ ^ ((J - 1) * w) := by
    rw [hsplit]; exact mul_le_of_le_one_right (pow_nonneg hρ0.le _) (pow_le_one₀ hρ0.le hρ1.le)
  have hYs0 : 0 < Y ^ s := pow_pos hY0 s
  refine ⟨J, hJ1, hJlo, hJhi, hJlo.trans (mul_le_mul_of_nonneg_right hle hYs0.le), ?_, ?_, ?_⟩
  · -- `ρ^{(J−1)w} = ρ^{Jw}/ρ^w ≤ ρ^{Jw} Y^δ`
    have h1 : ρ ^ ((J - 1) * w) ≤ ρ ^ (J * w) * Y ^ δ := by
      rw [hsplit]
      have : 1 ≤ ρ ^ w * Y ^ δ := by
        have := mul_le_mul_of_nonneg_right hρw (Real.rpow_nonneg hY0.le δ)
        rwa [← Real.rpow_add hY0, neg_add_cancel, Real.rpow_zero] at this
      nlinarith [pow_pos hρ0 ((J - 1) * w)]
    calc ρ ^ ((J - 1) * w) * Y ^ s ≤ ρ ^ (J * w) * Y ^ δ * Y ^ s :=
          mul_le_mul_of_nonneg_right h1 hYs0.le
      _ = (ρ ^ (J * w) * Y ^ s) * Y ^ δ := by ring
      _ ≤ Y ^ (2 * δ) * Y ^ δ := mul_le_mul_of_nonneg_right hJhi (by positivity)
      _ = Y ^ (3 * δ) := by rw [← Real.rpow_add hY0]; ring_nf
      _ ≤ Y ^ (4 * δ) := Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  · -- the deep band lies above the central band
    have h1 : ρ ^ (J * w) ≤ Y ^ (-(1 / 2 : ℝ)) := by
      have h2 : ρ ^ (J * w) ≤ Y ^ (2 * δ) / Y ^ s := by rw [le_div_iff₀ hYs0]; exact hJhi
      have h3 : Y ^ (2 * δ) / Y ^ s = Y ^ (2 * δ - s) := by
        rw [hYs, ← Real.rpow_sub hY0]
      rw [h3] at h2
      refine h2.trans (Real.rpow_le_rpow_of_exponent_le hY.le ?_)
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have h4 : ρ ^ (J * w) < ρ ^ ((A₄ + 1) * w + L) := lt_of_le_of_lt h1 hA
    by_contra hlt
    push Not at hlt
    have := pow_le_pow_of_le_one hρ0.le hρ1.le hlt.le
    linarith
  · -- the first entry lies below the deep band
    intro v hv
    have hv0 : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
    have h := cnegS_entry_ge hP hd hv0 (J := J * w + w + L) ?_
    · simpa using h
    have e : ρ ^ (J * w + w + L) = ρ ^ (w + L) * ρ ^ (J * w) := by
      rw [← pow_add]; ring_nf
    rw [e]
    push_cast
    calc 2 * (⌊β⌋₊ / (1 - ρ)) < k0 * ρ ^ (w + L) * Y ^ δ := hE
      _ ≤ k0 * ρ ^ (w + L) * (ρ ^ (J * w) * Y ^ s) :=
          mul_le_mul_of_nonneg_left hJlo (by positivity)
      _ = ρ ^ (w + L) * ρ ^ (J * w) * (k0 * Y ^ s) := by ring
      _ ≤ ρ ^ (w + L) * ρ ^ (J * w) * (v : ℝ) :=
          mul_le_mul_of_nonneg_left hv (by positivity)

/-- Paper: c:full-automata (quantitative evaluation): the number of deep pieces of a block,
`O(H^{10} Y^{4δ})` (the grid denominator `R ≤ 2H^{10}`, the upper coordinates `O(ρ^{(J−1)W})`,
the range `O(Y^s)` of `v` on the block). -/
theorem cxftu_label_count (hP : IsPisot β) (hd : 2 ≤ dimP β) {J w R s : ℕ} (hR : 1 ≤ R)
    {H Y Δ K3 δ : ℝ} (hH : 1 ≤ H) (hY : 1 ≤ Y) (hRH : (R : ℝ) ≤ 2 * H ^ 10) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ K3 * Y ^ s) (hK3 : 0 ≤ K3) (hδ : 0 ≤ δ)
    (hρY : csampRho β ^ ((J - 1) * w) * Y ^ s ≤ Y ^ (4 * δ)) :
    ∑ k, (|cxftuU (β := β) J w R k| * Δ + 1) + 1 ≤
      (2 * dimP β * (2 * cnegSDualM β * K3 + 1) + 1) * (H ^ 10 * Y ^ (4 * δ)) := by
  set ρ := csampRho β with hρdef
  have hρ0 : 0 < ρ := csep_rho_pos hP hd
  have hρ1 : ρ < 1 := csep_rho_lt_one hP hd
  have hM : 0 ≤ cnegSDualM β := by
    have h := cnegT_upV_le hρ0.le 0 ⟨0, by omega⟩
    rw [pow_zero, one_mul] at h
    exact (abs_nonneg _).trans h
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hu : ∀ k, |cxftuU (β := β) J w R k| ≤ R * (ρ ^ ((J - 1) * w) * cnegSDualM β) := by
    intro k
    refine Fin.addCases (fun m => ?_) (fun m => ?_) k
    · simp only [cxftuU, Fin.append_left]
      have hle : ρ ^ (J * w) ≤ ρ ^ ((J - 1) * w) :=
        pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      calc |cnegUpV β (J * w) m| ≤ ρ ^ (J * w) * cnegSDualM β := cnegT_upV_le hρ0.le _ m
        _ ≤ ρ ^ ((J - 1) * w) * cnegSDualM β := mul_le_mul_of_nonneg_right hle hM
        _ ≤ R * (ρ ^ ((J - 1) * w) * cnegSDualM β) :=
            le_mul_of_one_le_left (by positivity) hR1
    · simp only [cxftuU, Fin.append_right]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg R)]
      exact mul_le_mul_of_nonneg_left (cnegT_upV_le hρ0.le _ m) (Nat.cast_nonneg R)
  have hY0 : 0 < Y := by linarith
  have hHY : 1 ≤ H ^ 10 * Y ^ (4 * δ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (Real.one_le_rpow hY (by linarith))
  have hterm : ∀ k, |cxftuU (β := β) J w R k| * Δ + 1 ≤
      (2 * cnegSDualM β * K3 + 1) * (H ^ 10 * Y ^ (4 * δ)) := by
    intro k
    have h1 : |cxftuU (β := β) J w R k| * Δ ≤
        2 * cnegSDualM β * K3 * (H ^ 10 * (ρ ^ ((J - 1) * w) * Y ^ s)) := by
      calc |cxftuU (β := β) J w R k| * Δ ≤ (R * (ρ ^ ((J - 1) * w) * cnegSDualM β)) *
            (K3 * Y ^ s) := mul_le_mul (hu k) hΔ hΔ0 (by positivity)
        _ = R * (cnegSDualM β * K3) * (ρ ^ ((J - 1) * w) * Y ^ s) := by ring
        _ ≤ (2 * H ^ 10) * (cnegSDualM β * K3) * (ρ ^ ((J - 1) * w) * Y ^ s) := by
            gcongr
        _ = _ := by ring
    have h2 : 2 * cnegSDualM β * K3 * (H ^ 10 * (ρ ^ ((J - 1) * w) * Y ^ s)) ≤
        2 * cnegSDualM β * K3 * (H ^ 10 * Y ^ (4 * δ)) := by gcongr
    nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  nlinarith

end GelfondSarnak.PisotNumeration
