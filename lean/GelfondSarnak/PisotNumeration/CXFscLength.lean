import GelfondSarnak.PisotNumeration.CXFscFinite
import GelfondSarnak.Pisot.ParamCount

/-!
# The length estimates of `c:full-shift-coding`

Paper, Lemma `c:full-shift-coding`, first display, and its proof: "The top bound is immediate.
By Lemma `c:preperiod-entry`, after `ν^{−1} log_β(v+1) + O(1)` every remainder lies in a fixed
finite set, hence repeats within its cardinality. A conjugate of modulus `ρ` excludes entry
before `ν^{−1} log_β v − O(1)`. Thus fixed input shifts alter both ends by bounded amounts."

* `cxfsc_entry_lower`: `ρ^{j(v)+1} v ≤ 2⌊β⌋/(1 − ρ)` (from `cnegS_entry_ge`);
* `cxfsc_entry_upper`: a fixed `N₀` with `ρ^J v ≤ 1 → j(v) ≤ J + N₀` (the remainders below `−J`
  lie in a fixed finite set and repeat within its cardinality);
* `cxfsc_entry_shift`: `j(v + j) ≤ j(v) + D'` for a fixed `D'` (all `v`);
* `cxfsc_top_shift`: `M(v + j) ≤ M(v) + D` for a fixed `D` (all `v`);
* `cxfsc_length_holds : CXFscLengthStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A conjugate of modulus `ρ` excludes entry before `ν^{−1} log_β v − O(1)`:
`ρ^{j(v)+1} v ≤ 2⌊β⌋/(1 − ρ)`. -/
theorem cxfsc_entry_lower (hP : IsPisot β) (hd : 2 ≤ dimP β) (v : ℕ) :
    csampRho β ^ (ccharEntryIndex β (v : ℝ) + 1) * v ≤ 2 * (⌊β⌋₊ / (1 - csampRho β)) := by
  by_contra h
  push Not at h
  have := cnegS_entry_ge hP hd (v := (v : ℤ)) (Int.natCast_nonneg v)
    (J := ccharEntryIndex β (v : ℝ) + 1) (by simpa using h)
  simp only [Int.cast_natCast] at this
  omega

/-- Paper: c:preperiod-entry / c:full-shift-coding ("after `ν^{−1}log_β(v+1) + O(1)` every
remainder lies in a fixed finite set, hence repeats within its cardinality"): there is a fixed
`N₀` with `j(v) ≤ J + N₀` whenever `ρ^J v ≤ 1`. -/
theorem cxfsc_entry_upper (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ N₀ : ℕ, ∀ (v J : ℕ), csampRho β ^ J * v ≤ 1 → ccharEntryIndex β (v : ℝ) ≤ J + N₀ := by
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  have hρ0 := (csep_rho_pos hP hd).le
  set C : ℝ := ⌊β⌋₊ / (1 - csampRho β) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hF := finite_integral_bounded (β := β) (1 + C)
  refine ⟨hF.toFinset.card, fun v J hJ => ?_⟩
  have hv : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
  have hmem : ∀ i ∈ range (hF.toFinset.card + 1), cnegSRemE (β := β) (v : ℤ) (J + i) ∈
      hF.toFinset := by
    intro i _
    rw [Set.Finite.mem_toFinset]
    refine ⟨cnegS_remE_integral _ _, fun σ => ?_⟩
    by_cases hσ : σ = realEmb β
    · rw [hσ, realEmb_apply, Complex.norm_real, Real.norm_eq_abs, cnegS_remE_coe hβ hv,
        Int.cast_natCast]
      have hm := cxfsc_remNeg_mem hβ v (J + i)
      rw [abs_of_nonneg hm.1]
      linarith [hm.2]
    · have hs := norm_emb_gen_lt_one hP σ hσ
      have hle := csep_le_rho hσ
      have h1 := cnegS_remE_conj hβ hv σ hs (J + i)
      have h2 : ⌊β⌋₊ / (1 - ‖σ (gen β)‖) ≤ C :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      have h3 : ‖((v : ℤ) : ℂ) * σ (gen β) ^ (J + i)‖ ≤ 1 := by
        rw [norm_mul, norm_pow, Complex.norm_intCast, Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg _)]
        have hpow : ‖σ (gen β)‖ ^ (J + i) ≤ csampRho β ^ J := by
          calc ‖σ (gen β)‖ ^ (J + i) ≤ csampRho β ^ (J + i) :=
                pow_le_pow_left₀ (norm_nonneg _) hle _
            _ ≤ csampRho β ^ J := pow_le_pow_of_le_one hρ0 hρ.le (by omega)
        rw [mul_comm]
        calc ‖σ (gen β)‖ ^ (J + i) * (v : ℝ) ≤ csampRho β ^ J * v :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          _ ≤ 1 := hJ
      have h4 := norm_le_norm_add_norm_sub' (σ (cnegSRemE (v : ℤ) (J + i)))
        (((v : ℤ) : ℂ) * σ (gen β) ^ (J + i))
      linarith
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmem
  have hreal : ∀ i, ccharRemNeg β (v : ℝ) (J + i) = ((cnegSRemE (β := β) (v : ℤ) (J + i) : Fld β) : ℝ) :=
    fun i => by rw [cnegS_remE_coe hβ hv, Int.cast_natCast]
  have key : ∀ a b, a < b → cnegSRemE (β := β) (v : ℤ) (J + a) = cnegSRemE (v : ℤ) (J + b) →
      ccharEntryIndex β (v : ℝ) ≤ J + a := by
    intro a b hlt he
    have hper : CXFscPer β (ccharRemNeg β (v : ℝ) (J + a)) := by
      refine ⟨b - a, by omega, ?_⟩
      rw [← cxfsc_remNeg_add, show J + a + (b - a) = J + b by omega, hreal, hreal, he]
    exact Nat.sInf_le hper
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have := key a b h heq
    simp only [mem_range] at ha
    omega
  · have := key b a h heq.symm
    simp only [mem_range] at hb
    omega

/-- Paper: c:full-shift-coding ("fixed input shifts alter both ends by bounded amounts"),
the lower end: `j(v + j) ≤ j(v) + D'` for a fixed `D'` and all `v`. -/
theorem cxfsc_entry_shift (hP : IsPisot β) (hd : 2 ≤ dimP β) (j : ℕ) :
    ∃ D' : ℕ, ∀ v : ℕ, ccharEntryIndex β ((v + j : ℕ) : ℝ) ≤ ccharEntryIndex β (v : ℝ) + D' := by
  have hρ := csep_rho_lt_one hP hd
  have hρ0 := csep_rho_pos hP hd
  obtain ⟨N₀, hN₀⟩ := cxfsc_entry_upper hP hd
  set C : ℝ := ⌊β⌋₊ / (1 - csampRho β) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * C + j + 1) by positivity) hρ
  refine ⟨1 + K + N₀, fun v => ?_⟩
  have h1 := cxfsc_entry_lower hP hd v
  set J := ccharEntryIndex β (v : ℝ)
  have h2 : csampRho β ^ (J + 1 + K) * ((v + j : ℕ) : ℝ) ≤ 1 := by
    have hpj : csampRho β ^ (J + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ.le
    have e : csampRho β ^ (J + 1) * ((v + j : ℕ) : ℝ) ≤ 2 * C + j := by
      push_cast
      have : csampRho β ^ (J + 1) * (j : ℝ) ≤ j :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) hpj
      nlinarith
    have hK' : csampRho β ^ K * (2 * C + j + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hK
    rw [pow_add]
    calc csampRho β ^ (J + 1) * csampRho β ^ K * ((v + j : ℕ) : ℝ)
        = csampRho β ^ K * (csampRho β ^ (J + 1) * ((v + j : ℕ) : ℝ)) := by ring
      _ ≤ csampRho β ^ K * (2 * C + j + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0.le _)
      _ ≤ 1 := hK'.le
  have := hN₀ (v + j) (J + 1 + K) h2
  omega

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:full-shift-coding, the upper end: `M(v + j) ≤ M(v) + D` for a fixed `D` with
`j + 1 < β^D`. -/
theorem cxfsc_top_shift (hβ : 1 < β) (j : ℕ) :
    ∃ D : ℕ, (j : ℝ) + 1 < β ^ D ∧
      ∀ v : ℕ, topPlace β ((v + j : ℕ) : ℝ) ≤ topPlace β (v : ℝ) + D := by
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt ((j : ℝ) + 1) hβ
  refine ⟨D, hD, fun v => Nat.sInf_le ?_⟩
  show ((v + j : ℕ) : ℝ) < β ^ (topPlace β (v : ℝ) + D)
  have h1 := lt_pow_topPlace hβ (v : ℝ)
  have h2 : (1 : ℝ) ≤ β ^ topPlace β (v : ℝ) := one_le_pow₀ hβ.le
  rw [pow_add]
  push_cast
  nlinarith

/-- `log_β v / ν = log v / log(1/ρ)`. -/
theorem cxfsc_logb_div_nu (hP : IsPisot β) (hd : 2 ≤ dimP β) (x : ℝ) :
    Real.logb β x / csampNu β = Real.log x / Real.log (1 / csampRho β) := by
  have hβ : 1 < β := hP.2.1
  have hlb : 0 < Real.log β := Real.log_pos hβ
  unfold csampNu Real.logb
  have hl : Real.log (1 / csampRho β) ≠ 0 := by
    rw [one_div, Real.log_inv]
    have := Real.log_neg (csep_rho_pos hP hd) (csep_rho_lt_one hP hd)
    linarith
  field_simp

/-- Paper: c:full-shift-coding, first display: `M(v) = log_β v + O(1)` and
`j(v) = ν^{−1} log_β v + O(1)`. -/
theorem cxfsc_length_holds : CXFscLengthStatement := by
  intro β _ hP hint
  have hd : 2 ≤ dimP β := two_le_dimP fun n h => hint n h.symm
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  have hρ0 := csep_rho_pos hP hd
  obtain ⟨N₀, hN₀⟩ := cxfsc_entry_upper hP hd
  set C : ℝ := ⌊β⌋₊ / (1 - csampRho β) with hC
  have hC0 : 0 < C := div_pos (by exact_mod_cast Nat.floor_pos.mpr hβ.le) (by linarith)
  set lr : ℝ := Real.log (1 / csampRho β) with hlr
  have hlr0 : 0 < lr := by
    rw [hlr, one_div, Real.log_inv]
    linarith [Real.log_neg hρ0 hρ]
  have hlogρ : Real.log (csampRho β) = -lr := by rw [hlr, one_div, Real.log_inv]; ring
  refine ⟨1 + |Real.log (2 * C)| / lr + N₀, fun v hv => ⟨?_, ?_⟩⟩
  · -- the top place
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hvpos : (0 : ℝ) < v := by linarith
    set t := topPlace β (v : ℝ)
    have ht : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      have h1 := lt_pow_topPlace hβ (v : ℝ)
      rw [show topPlace β (v : ℝ) = 0 from this, pow_zero] at h1
      linarith
    have hup := lt_pow_topPlace hβ (v : ℝ)
    have hlow : β ^ (t - 1) ≤ v := pow_le_of_lt_topPlace (by omega)
    have h1 : Real.logb β v < t := by
      rw [Real.logb_lt_iff_lt_rpow hβ hvpos, Real.rpow_natCast]; exact hup
    have h2 : ((t - 1 : ℕ) : ℝ) ≤ Real.logb β v := by
      rw [Real.le_logb_iff_rpow_le hβ hvpos, Real.rpow_natCast]; exact hlow
    have h3 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by push_cast [ht]; ring
    rw [abs_le]
    have : 0 ≤ |Real.log (2 * C)| / lr := div_nonneg (abs_nonneg _) hlr0.le
    constructor <;> nlinarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  · -- the entry index
    rw [cxfsc_logb_div_nu hP hd]
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hvpos : (0 : ℝ) < v := by linarith
    set J := ccharEntryIndex β (v : ℝ)
    set L := Real.log v / lr
    have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hv1) hlr0.le
    -- lower bound
    have hlo := cxfsc_entry_lower hP hd v
    have hlo' : ((J : ℝ) + 1) * (-lr) + Real.log v ≤ Real.log (2 * C) := by
      have hpos : 0 < csampRho β ^ (J + 1) * v := by positivity
      have := Real.log_le_log hpos hlo
      rw [Real.log_mul (by positivity) hvpos.ne', Real.log_pow, hlogρ] at this
      push_cast at this
      linarith
    have hlo2 : L - Real.log (2 * C) / lr - 1 ≤ J := by
      have : Real.log v - Real.log (2 * C) ≤ ((J : ℝ) + 1) * lr := by linarith
      have h' : (Real.log v - Real.log (2 * C)) / lr ≤ (J : ℝ) + 1 := by
        rw [div_le_iff₀ hlr0]; exact this
      rw [sub_div] at h'
      linarith
    -- upper bound
    set J₀ := ⌈L⌉₊
    have hJ₀ : csampRho β ^ J₀ * v ≤ 1 := by
      have hpos : 0 < csampRho β ^ J₀ * v := by positivity
      rw [← Real.log_nonpos_iff hpos.le, Real.log_mul (by positivity) hvpos.ne', Real.log_pow,
        hlogρ]
      have h1 : L ≤ J₀ := Nat.le_ceil L
      have h2 : Real.log v = L * lr := by rw [div_mul_cancel₀ _ hlr0.ne']
      rw [h2]
      nlinarith
    have hup := hN₀ v J₀ hJ₀
    have hup2 : (J : ℝ) ≤ L + 1 + N₀ := by
      have h1 : (J₀ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
      have : (J : ℝ) ≤ J₀ + N₀ := by exact_mod_cast hup
      linarith
    have habs : -|Real.log (2 * C)| ≤ Real.log (2 * C) := neg_abs_le _
    have hdiv : -(|Real.log (2 * C)| / lr) ≤ Real.log (2 * C) / lr := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right habs hlr0.le
    have hdiv2 : Real.log (2 * C) / lr ≤ |Real.log (2 * C)| / lr :=
      div_le_div_of_nonneg_right (le_abs_self _) hlr0.le
    have : 0 ≤ |Real.log (2 * C)| / lr := div_nonneg (abs_nonneg _) hlr0.le
    rw [abs_le]
    constructor <;> linarith

end GelfondSarnak.PisotNumeration
