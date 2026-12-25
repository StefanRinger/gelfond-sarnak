import GelfondSarnak.PisotNumeration.CCubeLNorm
import GelfondSarnak.Pisot.TrialChain

/-!
# Zero runs, stable displacements and the finite set of changes (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "There is an open box forcing `g₀`
consecutive zeros. In a marker chart, choose a whole greedy cylinder inside an open horizontal
interval, append `g₀` zeros, and choose a strict interior subinterval." "For sufficiently negative
`h` it also has the representative `(0, (β^{−h}Δ)')` of norm `O_Δ(ρ^{−h})`."

* `ccubeL_zero_box`: a box in a marker chart below which every coding has `g₀` zeros.
* `ccubeL_stable_vec`: `π(physPoint(−phys c))` for an integer vector `c` is the projection of a
  vector with coordinates bounded by the conjugates of `c`.
* `ccubeL_zinv_vec`: `β^m Δ`, `Δ ∈ ℤ[1/β]`, is the physical value of an integer vector whose
  conjugates decay geometrically.
* `ccubeL_guarded_of`: a factor of a legal word between two zero runs is guarded.
* `ccubeLAllCh`: the finite set of all valid changes with a given shift.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:cube (an open box forcing `g₀` zeros). -/
theorem ccubeL_zero_box (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε) :
    ∃ (ξz : Fin (dimP β) → ℝ) (rz : ℝ) (nz : ℕ), 0 < rz ∧
      ∀ (q : CTorV β) (m n : ℕ), (ctorA β)^[m] q ∈ ctorProj '' ctorBox ξz rz →
        m + J₀ + nz + g0 β ≤ n →
        ∀ w ∈ ccubeWords n q, CCubeHas (m + J₀ + nz) (List.replicate (g0 β) 0) w := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have ha : a ∈ ctorBox a ε := fun k => by simp [hε]
  obtain ⟨hρa0, hρa1⟩ := ccubeK_rem_lt_one hmark ha
  set ρa := ccubeKRem β J₀ c₀ a with hρa
  set Ss : ℝ := ∑ k : Fin (dimP β), |eta β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  set Clip : ℝ := β ^ J₀ * (∑ k : Fin (dimP β), β ^ (k : ℕ)) with hClip
  have hClip0 : 0 ≤ Clip := by positivity
  obtain ⟨nz, hnz⟩ := ccubeL_exists_pow_gt hβ (8 * (Ss + 1) / ε)
  set wz := ccubeGreedy β nz ρa with hwz
  have hwzlen : wz.length = nz := ccube_length_greedy nz ρa
  have hwzleg : Legal β wz := legalFrom_greedy hβ nz ρa 1 hρa0.le hρa1 le_rfl
  have hpre : hornerR β wz + (betaMap β)^[nz] ρa = β ^ nz * ρa :=
    pre_add_iterate hβ0.le hρa0.le hρa1 nz
  have hT := iterate_betaMap_mem (β := β) hρa0.le hρa1 nz
  set u := wz ++ List.replicate (g0 β) 0 with hu
  have hcapw : capAfter β 1 wz ∈ caps β := capAfter_mem_caps (one_mem_caps β) hwzleg
  have hzc := ccube_zeros_cap hP hcapw
  have huleg : Legal β u := by
    unfold Legal; rw [hu, legalFrom_append]; exact ⟨hwzleg, hzc.1⟩
  have hucap : capAfter β 1 u = 1 := by rw [hu, capAfter_append]; exact hzc.2
  have hulen : u.length = nz + g0 β := by simp [hu, hwzlen]
  have hpu : 0 < β ^ u.length := pow_pos hβ0 _
  have hpnz : 0 < β ^ nz := pow_pos hβ0 _
  set ρs := (hornerR β u + 1 / 2) / β ^ u.length with hρs
  have hvalu : hornerR β u = hornerR β wz * β ^ g0 β := by
    rw [hu, ccarry_hornerR_append_zeros]
  have hρs_eq : ρs = hornerR β wz / β ^ nz + 1 / 2 / β ^ u.length := by
    rw [hρs, add_div, hvalu, hulen, pow_add]
    field_simp
  have hρdist : |ρs - ρa| ≤ 2 / β ^ nz := by
    have e1 : hornerR β wz / β ^ nz = ρa - (betaMap β)^[nz] ρa / β ^ nz := by
      field_simp; linarith
    have e2 : 1 / 2 / β ^ u.length ≤ 1 / β ^ nz := by
      rw [div_div, div_le_div_iff₀ (by positivity) hpnz, one_mul, hulen, pow_add]
      have : (1 : ℝ) ≤ β ^ g0 β := one_le_pow₀ hβ.le
      nlinarith
    rw [hρs_eq, e1]
    have e3 : (betaMap β)^[nz] ρa / β ^ nz ≤ 1 / β ^ nz :=
      div_le_div_of_nonneg_right hT.2.le hpnz.le
    have e4 : 0 ≤ (betaMap β)^[nz] ρa / β ^ nz := div_nonneg hT.1 hpnz.le
    have e5 : 0 ≤ 1 / 2 / β ^ u.length := by positivity
    have e6 : 1 / β ^ nz ≤ 2 / β ^ nz := div_le_div_of_nonneg_right (by norm_num) hpnz.le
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
    have h2 : 2 / β ^ nz < ε / (4 * (Ss + 1)) := by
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

/-! ### Stable displacements -/

variable (β) in
/-- `D = ∑_k ∑_σ ‖σ(β^∨_k)‖`. -/
def ccubeLDual : ℝ := ∑ k : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β k)‖

theorem ccubeL_dual_nonneg : 0 ≤ ccubeLDual β :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The projection of the physical point of an integer vector `c` is the projection of a vector
with coordinates bounded by the conjugates of `c`. -/
theorem ccubeL_stable_vec (c : Fin (dimP β) → ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (c k : ℝ))‖ ≤ B) :
    ∃ v : Fin (dimP β) → ℝ, ctorProj (physPoint β (-phys β (fun k => (c k : ℝ)))) = ctorProj v ∧
      ∀ k, |v k| ≤ B * ccubeLDual β := by
  classical
  set cv : Fin (dimP β) → ℝ := fun k => (c k : ℝ) with hcv
  set v := cv - physPoint β (phys β cv) with hv
  refine ⟨v, ?_, fun k => ?_⟩
  · have e : physPoint β (-phys β cv) = v + fun k => ((-c k : ℤ) : ℝ) := by
      funext k; simp [hv, hcv, physPoint]; ring
    rw [e, ctorProj_add_intVec]
  · have h := coord_eq_sum_conjF v k
    have hv0 : conjF β (realEmb β) v = 0 := by
      rw [conjF_realEmb, hv, phys_sub, phys_physPoint, sub_self, Complex.ofReal_zero]
    have hvσ : ∀ σ : Emb β, σ ≠ realEmb β → conjF β σ v = conjF β σ cv := by
      intro σ hσ
      rw [hv, ccubeL_conjF_sub, conjF_physPoint σ hσ, sub_zero]
    have hk : |v k| ≤ ∑ σ : Emb β, B * ‖σ (dualB β k)‖ := by
      have : ‖((v k : ℝ) : ℂ)‖ = |v k| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [← this, h]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [norm_mul]
      by_cases hσ : σ = realEmb β
      · rw [hσ, hv0, norm_zero, zero_mul]; positivity
      · rw [hvσ σ hσ]
        exact mul_le_mul_of_nonneg_right (hB σ hσ) (norm_nonneg _)
    refine hk.trans ?_
    rw [← Finset.mul_sum, ccubeLDual]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    exact Finset.single_le_sum (f := fun k => ∑ σ : Emb β, ‖σ (dualB β k)‖)
      (fun k _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)

/-- The nonreal conjugates of `β` are uniformly below some `ρ < 1`. -/
theorem ccubeL_conj_rate (hP : IsPisot β) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (gen β)‖ ≤ ρ := by
  classical
  set S := Finset.univ.filter fun σ : Emb β => σ ≠ realEmb β
  by_cases hS : S.Nonempty
  · obtain ⟨σ₀, hσ₀, hmax⟩ := S.exists_max_image (fun σ => ‖σ (gen β)‖) hS
    refine ⟨‖σ₀ (gen β)‖, norm_nonneg _, norm_emb_gen_lt_one hP σ₀ (Finset.mem_filter.1 hσ₀).2,
      fun σ hσ => hmax σ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩)⟩
  · refine ⟨0, le_rfl, one_pos, fun σ hσ => absurd ⟨σ, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hσ⟩⟩ hS⟩

/-- `β^m Δ` for `Δ ∈ ℤ[1/β]` is the physical value of an integer vector with geometrically
decaying conjugates. -/
theorem ccubeL_zinv_vec (hP : IsPisot β) {Δ : ℝ} (hΔ : Δ ∈ ZInv β) :
    ∃ (N : ℕ) (B ρ : ℝ), 0 ≤ B ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m : ℕ, N ≤ m → ∃ c : Fin (dimP β) → ℤ,
      phys β (fun k => (c k : ℝ)) = β ^ m * Δ ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (c k : ℝ))‖ ≤ B * ρ ^ (m - N) := by
  obtain ⟨N, hN⟩ := zinv_mul_pow_mem hP hΔ
  obtain ⟨cz, hcz⟩ := exists_int_coords (β := β) hN
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ccubeL_conj_rate hP
  set B := ∑ σ : Emb β, ‖conjF β σ (fun k => (cz k : ℝ))‖ with hB
  refine ⟨N, B, ρ, Finset.sum_nonneg fun _ _ => norm_nonneg _, hρ0, hρ1, fun m hm => ?_⟩
  obtain ⟨c', hc'⟩ := ctorTor_Amul_iter_intVec (β := β) (m - N) cz
  refine ⟨c', ?_, fun σ hσ => ?_⟩
  · rw [← hc', ctorTor_phys_Amul_iter, phys_intVec, ← hcz, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hm]
  · rw [← hc', ctorTor_conjF_Amul_iter, norm_mul, norm_pow, mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hρ σ hσ) _) (by positivity)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    exact Finset.single_le_sum (f := fun σ : Emb β => ‖conjF β σ (fun k => (cz k : ℝ))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)

/-! ### Guarded factors and the finite set of changes -/

omit [Fact (IsIntegral ℤ β)] in
/-- A factor of a legal word is legal. -/
theorem ccubeL_legal_factor (hβ : 0 < β) {w : List ℕ} (hw : Legal β w) (o ℓ : ℕ) :
    Legal β ((w.drop o).take ℓ) := by
  have h := hw
  rw [← List.take_append_drop o w, Legal, legalFrom_append] at h
  have h2 := ctorTor_legalFrom_mono hβ.le _ _ _ (ctorTor_capAfter_le_one hβ.le h.1) h.2
  rw [← List.take_append_drop ℓ (w.drop o), legalFrom_append] at h2
  exact h2.1

omit [Fact (IsIntegral ℤ β)] in
/-- The factor of a legal word between two zero runs of length `g₀` is guarded. -/
theorem ccubeL_guarded_of (hβ : 0 < β) {w : List ℕ} (hw : Legal β w) {o o₂ : ℕ}
    (ho : o + g0 β ≤ o₂) (hz1 : CCubeHas o (List.replicate (g0 β) 0) w)
    (hz2 : CCubeHas o₂ (List.replicate (g0 β) 0) w) (hlen : o₂ + g0 β ≤ w.length) :
    CCubeGuarded β ((w.drop o).take (o₂ + g0 β - o)) := by
  set g := g0 β
  refine ⟨(w.drop (o + g)).take (o₂ - (o + g)), ?_, ?_⟩
  · rw [show (w.drop (o + g)).take (o₂ - (o + g)) = (w.drop (o + g)).take (o₂ - (o + g)) from rfl]
    exact ccubeL_legal_factor hβ hw _ _
  · unfold CCubeHas at hz1 hz2
    simp only [List.length_replicate] at hz1 hz2
    have e1 : (w.drop o).take (o₂ + g - o) = (w.drop o).take g ++
        ((w.drop (o + g)).take (o₂ - (o + g)) ++ (w.drop o₂).take g) := by
      rw [show o₂ + g - o = g + ((o₂ - (o + g)) + g) by omega, List.take_add, List.drop_drop,
        List.take_add, List.drop_drop]
      rw [show o + g + (o₂ - (o + g)) = o₂ by omega]
    rw [e1, hz1, hz2, List.append_assoc]

open Classical in
variable (β) in
/-- The finite set of all valid changes `(o, I, I')` at the depth `n` with the shift `s` and
digits at most `⌊β⌋`. -/
def ccubeLAllCh (n : ℕ) (s : ℝ) : Finset (ℕ × List ℕ × List ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (((Finset.range (n + 1)).biUnion fun k => ctorWords ⌊β⌋₊ k) ×ˢ
    ((Finset.range (n + 1)).biUnion fun k => ctorWords ⌊β⌋₊ k))).filter
      fun e => CCubeKChange β n e ∧ ccubeKDelta β e = s

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeL_mem_allCh (hP : IsPisot β) {n : ℕ} {s : ℝ} {e : ℕ × List ℕ × List ℕ}
    (he : CCubeKChange β n e) (hs : ccubeKDelta β e = s) : e ∈ ccubeLAllCh β n s := by
  classical
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hw : ∀ P : List ℕ, CCubeGuarded β P → P.length ≤ n →
      P ∈ (Finset.range (n + 1)).biUnion fun k => ctorWords ⌊β⌋₊ k := by
    intro P hP' hl
    refine Finset.mem_biUnion.2 ⟨P.length, Finset.mem_range.2 (by omega), ?_⟩
    exact ctorTor_mem_words _ _ P rfl (ctorTor_legal_digit_le hβ0 (ccube_guarded_legal hP hP'))
  unfold ccubeLAllCh
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, hw _ h1 (by omega), hw _ h2 (by omega)⟩, ⟨h1, h2, h3, h4⟩, hs⟩

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeL_allCh_spec {n : ℕ} {s : ℝ} {e : ℕ × List ℕ × List ℕ}
    (he : e ∈ ccubeLAllCh β n s) : CCubeKChange β n e ∧ ccubeKDelta β e = s := by
  classical
  unfold ccubeLAllCh at he
  exact (Finset.mem_filter.1 he).2

end GelfondSarnak.PisotNumeration
