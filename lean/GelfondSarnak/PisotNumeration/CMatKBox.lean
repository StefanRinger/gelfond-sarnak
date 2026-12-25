import GelfondSarnak.PisotNumeration.CCubeLZero
import GelfondSarnak.PisotNumeration.CMatKType

/-!
# A box forcing a guarded word (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "At the reference centre choose
the four reference words of every certificate together with the compensating words; a small box
of the chart forces this layout."

`cmatK_word_box`: for every guarded word `X` there is an open box such that every point whose
chart at the depth `m` lies in the box carries `X` at the place `m + J₀ + n_z` in all its codings
(the proof of `ccubeL_zero_box` with `0^{g₀}` replaced by `X`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:matrix-cube (an open box forcing a guarded word below the marker). -/
theorem cmatK_word_box (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε) {X : List ℕ}
    (hX : CCubeGuarded β X) :
    ∃ (ξz : Fin (dimP β) → ℝ) (rz : ℝ) (nz : ℕ), 0 < rz ∧
      ∀ (q : CTorV β) (m n : ℕ), (ctorA β)^[m] q ∈ ctorProj '' ctorBox ξz rz →
        m + J₀ + nz + X.length ≤ n →
        ∀ w ∈ ccubeWords n q, CCubeHas (m + J₀ + nz) X w := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have ha : a ∈ ctorBox a ε := fun k => by simp [hε]
  obtain ⟨hρa0, hρa1⟩ := ccubeK_rem_lt_one hmark ha
  set ρa := ccubeKRem β J₀ c₀ a with hρa
  set Ss : ℝ := ∑ k : Fin (dimP β), |eta β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  set Clip : ℝ := β ^ J₀ * (∑ k : Fin (dimP β), β ^ (k : ℕ)) with hClip
  have hClip0 : 0 ≤ Clip := by positivity
  obtain ⟨nz, hnz⟩ := ccubeL_exists_pow_gt hβ (12 * (Ss + 1) / ε)
  set wz := ccubeGreedy β nz ρa with hwz
  have hwzlen : wz.length = nz := ccube_length_greedy nz ρa
  have hwzleg : Legal β wz := legalFrom_greedy hβ nz ρa 1 hρa0.le hρa1 le_rfl
  have hpre : hornerR β wz + (betaMap β)^[nz] ρa = β ^ nz * ρa :=
    pre_add_iterate hβ0.le hρa0.le hρa1 nz
  have hT := iterate_betaMap_mem (β := β) hρa0.le hρa1 nz
  set u := wz ++ X with hu
  have hcapw : capAfter β 1 wz ∈ caps β := capAfter_mem_caps (one_mem_caps β) hwzleg
  have hzc := cmatK_guarded_cap hP hX hcapw
  have huleg : Legal β u := by
    unfold Legal; rw [hu, legalFrom_append]; exact ⟨hwzleg, hzc.1⟩
  have hucap : capAfter β 1 u = 1 := by rw [hu, capAfter_append]; exact hzc.2
  have hulen : u.length = nz + X.length := by simp [hu, hwzlen]
  have hpu : 0 < β ^ u.length := pow_pos hβ0 _
  have hpnz : 0 < β ^ nz := pow_pos hβ0 _
  set ρs := (hornerR β u + 1 / 2) / β ^ u.length with hρs
  have hX1 : hornerR β X ≤ β ^ X.length := by
    have hl : LegalFrom β 1 X :=
      (cmatK_guarded_cap hP hX (one_mem_caps β)).1
    have h := hornerR_add_capAfter_le hβ0.le X 1 hl
    have hc : 0 ≤ capAfter β 1 X := by
      rw [(cmatK_guarded_cap hP hX (one_mem_caps β)).2]; norm_num
    linarith
  have hX0 : 0 ≤ hornerR β X := hornerR_nonneg hβ0.le X
  have hpX : 0 < β ^ X.length := pow_pos hβ0 _
  have hρs_eq : ρs = hornerR β wz / β ^ nz + (hornerR β X + 1 / 2) / β ^ u.length := by
    rw [hρs, hu, hornerR_append', List.length_append, hwzlen, pow_add]
    field_simp
    ring
  have hρdist : |ρs - ρa| ≤ 3 / β ^ nz := by
    have e1 : hornerR β wz / β ^ nz = ρa - (betaMap β)^[nz] ρa / β ^ nz := by
      field_simp; linarith
    have e2 : (hornerR β X + 1 / 2) / β ^ u.length ≤ 2 / β ^ nz := by
      rw [hulen, pow_add, div_le_div_iff₀ (by positivity) hpnz]
      have : (1 : ℝ) ≤ β ^ X.length := one_le_pow₀ hβ.le
      nlinarith
    rw [hρs_eq, e1]
    have e3 : (betaMap β)^[nz] ρa / β ^ nz ≤ 1 / β ^ nz :=
      div_le_div_of_nonneg_right hT.2.le hpnz.le
    have e4 : 0 ≤ (betaMap β)^[nz] ρa / β ^ nz := div_nonneg hT.1 hpnz.le
    have e5 : 0 ≤ (hornerR β X + 1 / 2) / β ^ u.length := by positivity
    have e6 : 2 / β ^ nz + 1 / β ^ nz = 3 / β ^ nz := by ring
    rw [abs_le]; constructor <;> linarith
  set ξz := a + physPoint β (-((ρs - ρa) / β ^ J₀)) with hξz
  have hremz : ccubeKRem β J₀ c₀ ξz = ρs := by
    rw [hξz, ccubeK_rem_add_physPoint]; field_simp; ring
  set rz := min (ε / 4) (1 / 2 / β ^ u.length / (2 * (Clip + 1))) with hrz
  have hrz0 : 0 < rz := lt_min (by positivity) (by positivity)
  refine ⟨ξz, rz, nz, hrz0, ?_⟩
  rintro q m n ⟨yy, hyy, hqy⟩ hmn
  have hpJ : 1 ≤ β ^ J₀ := one_le_pow₀ hβ.le
  have hξa : ∀ k, |ξz k - a k| < ε / 4 := by
    intro k
    simp only [hξz, Pi.add_apply, add_sub_cancel_left]
    refine (ccubeL_physPoint_abs _ k).trans_lt ?_
    rw [abs_neg, abs_div, abs_of_pos (pow_pos hβ0 _)]
    have h2 : 3 / β ^ nz < ε / (4 * (Ss + 1)) := by
      rw [div_lt_div_iff₀ hpnz (by positivity)]
      rw [div_lt_iff₀ hε] at hnz
      nlinarith
    exact ccubeL_aux1 (abs_nonneg _) hSs0 hpJ (lt_of_le_of_lt hρdist h2)
  have hyybox : yy ∈ ctorBox a ε := by
    intro k
    have h1 := hyy k
    have h2 := hξa k
    have h3 : rz ≤ ε / 4 := min_le_left _ _
    calc |yy k - a k| ≤ |yy k - ξz k| + |ξz k - a k| := by
          rw [show yy k - a k = (yy k - ξz k) + (ξz k - a k) by ring]; exact abs_add_le _ _
      _ < ε := by linarith
  have hlip := ccubeL_rem_lip hP J₀ c₀ yy ξz (r := rz) (fun k => (hyy k).le)
  rw [hremz] at hlip
  have hcl : Clip * rz < 1 / 2 / β ^ u.length := by
    have := ccubeL_aux3 (C := Clip) (J := 1) (g := 1 / 2 / β ^ u.length) hClip0 one_pos
      (by positivity) (ε / 4)
    simpa [hrz] using this
  have h0 : hornerR β u / β ^ u.length < ccubeKRem β J₀ c₀ yy := by
    have : hornerR β u / β ^ u.length = ρs - 1 / 2 / β ^ u.length := by
      rw [hρs, add_div]; ring
    rw [this]; have := (abs_le.1 hlip).1; linarith
  have h1 : ccubeKRem β J₀ c₀ yy < (hornerR β u + 1) / β ^ u.length := by
    have : (hornerR β u + 1) / β ^ u.length = ρs + 1 / 2 / β ^ u.length := by
      rw [hρs]; ring
    rw [this]; have := (abs_le.1 hlip).2; linarith
  intro w hw
  have hn : m + J₀ + u.length ≤ n := by rw [hulen]; omega
  have := ccubeL_has_right (ccubeL_marker_reads hP hmark hyybox hqy.symm huleg hucap h0 h1 hn w hw)
  rwa [hwzlen] at this

end GelfondSarnak.PisotNumeration
