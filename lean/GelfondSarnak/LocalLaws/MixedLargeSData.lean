import GelfondSarnak.LocalLaws.MixedLargeSFrame
import GelfondSarnak.LocalLaws.MixedLargeSTrans
import GelfondSarnak.PisotNumeration.COstSDirMass
import GelfondSarnak.PisotNumeration.COstSOffW

/-!
# The data measure of case Z and the slope tests

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z: "The inner step
is `d = B_p D_0 u`" and Section `cllt:mixed-tests`, "Slope tests: … with `D_0 u` in place of
`u` … the weight is that of `cllt:jointweight` at `D_0 u`".

* `mixedsData`: the data measure on the atoms `(y, u) ∈ J_g × [1, U]` with masses `w(y,u)/(YU)`
  and the datum of `PisotNumeration.COst.costsDatum` at the step parameter `D₀ u` (step `B_p D₀ u`,
  velocities `s a_s m_i^s y^{s−1} D₀ u α`);
* `mixeds_hypZ_restrict`, `mixeds_hypZ_empty`: deleting atoms, the empty measure;
* `mixeds_rowWeight_law`, `mixeds_weighted_small`, `mixeds_slope_mass`: the reserved-row law of
  the weight at `D₀ u` and the small-value counting (copies of `PisotNumeration.csmp2_weighted_small` and
  `PisotNumeration.csmp2_slope_mass` for the weight `mixedsW`);
* `mixeds_dir_test`: the direction tests (copy of `PisotNumeration.COst.costs_dir_test` for the data
  measure `mixedsData`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Parameters Filter Finset

/-! ## The data measure -/

/-- Paper: `cllt:mixed-translation`, case Z: the data measure on `J_g × [1, U]` with masses
`w(y,u)/(YU)` and the datum at the step parameter `D₀ u`. -/
def mixedsData (a : ℕ → ℕ) {sh : COstLShape} (pp : COstSPoly sh) (Jg : Finset ℤ) (U : ℕ)
    (Y : ℝ) (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) (D₀ : ℕ) (hD₀ : 1 ≤ D₀) :
    COstLData sh where
  count := (csmp2Atoms Jg U).card
  mass ι := w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U)
  mass_nonneg ι := div_nonneg (hw _ _) (by positivity)
  datum ι := costsDatum a pp (csmp2Atom Jg U ι).1.1 (D₀ * (csmp2Atom Jg U ι).1.2)
    (Nat.mul_pos hD₀ (csmp2Atoms_u (csmp2Atom Jg U ι)))

section data

variable (a : ℕ → ℕ) {sh : COstLShape} (pp : COstSPoly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ)
  (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) (D₀ : ℕ) (hD₀ : 1 ≤ D₀)

theorem mixeds_data_sum_real (G : ℤ × ℕ → ℝ) :
    ∑ ι, (mixedsData a pp Jg U Y hY w hw D₀ hD₀).mass ι * G (csmp2Atom Jg U ι).1 =
      Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G (y, u.toNat)) :=
  costsData_sum (a := a) pp Jg U Y hY w hw G

theorem mixeds_data_sum (H : ℤ × ℕ → ℂ) :
    ∑ ι, ((mixedsData a pp Jg U Y hY w hw D₀ hD₀).mass ι : ℂ) * H (csmp2Atom Jg U ι).1 =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, cupMean U (fun u => (w y u : ℂ) * H (y, u.toNat)) :=
  costs_data_sum (a := a) pp Jg U Y hY w hw H

theorem mixeds_mass_pos (ι : Fin (mixedsData a pp Jg U Y hY w hw D₀ hD₀).count)
    (hι : 0 < (mixedsData a pp Jg U Y hY w hw D₀ hD₀).mass ι) :
    w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 ≠ 0 :=
  costs_mass_pos (a := a) pp Jg U Y hY w hw ι hι

/-- The offset masses of `mixedsData` and of `costsData` agree (the polynomials of a datum do
not depend on the step parameter). -/
theorem mixeds_offsetMass_eq (N : ℝ) (j : Fin sh.nS) (b ℓ : ℝ) :
    costlOffsetMass a sh N (mixedsData a pp Jg U Y hY w hw D₀ hD₀) j b ℓ =
      costlOffsetMass a sh N (costsData a pp Jg U Y hY w hw) j b ℓ := rfl

theorem mixeds_data_mass :
    ∑ ι, (mixedsData a pp Jg U Y hY w hw D₀ hD₀).mass ι = Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (w y) :=
  costs_data_mass (a := a) pp Jg U Y hY w hw

end data

/-! ## Restricted and empty data -/

/-- Deleting atoms keeps the tests of case Z. -/
theorem mixeds_hypZ_restrict {sh : MixedZShape} {fr : MixedFrame sh.ng sh.cs.nfam} {ε N : ℝ}
    {data : COstLData sh.ost} (h : MixedLocalHypZ sh fr ε N data) (keep : Fin data.count → Prop)
    [DecidablePred keep] : MixedLocalHypZ sh fr ε N (costsRestrict data keep) where
  mass_le := (Finset.sum_le_sum fun ι _ => costs_restrict_mass_le data keep ι).trans h.mass_le
  root ι hι := h.root ι (costs_restrict_pos data keep ι hι)
  affine ι hι := h.affine ι (costs_restrict_pos data keep ι hι)
  dir := by
    obtain ⟨bad, hbad, hgood⟩ := h.dir
    exact ⟨bad, (Finset.sum_le_sum fun ι _ => costs_restrict_mass_le data keep ι).trans hbad,
      fun ι hι hnb => hgood ι (costs_restrict_pos data keep ι hι) hnb⟩
  offset j hj hjs b ℓ h0 h1 := by
    refine le_trans ?_ (h.offset j hj hjs b ℓ h0 h1)
    unfold costlOffsetMass
    refine Finset.sum_le_sum fun ι _ => mul_le_mul_of_nonneg_right
      (costs_restrict_mass_le data keep ι) ?_
    unfold cupRealMean
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
    beta_reduce
    split_ifs <;> norm_num

/-- The empty data measure satisfies the tests of case Z. -/
theorem mixeds_hypZ_empty (sh : MixedZShape) (fr : MixedFrame sh.ng sh.cs.nfam) (ε N : ℝ)
    (hmB : 0 ≤ sh.massBound) (hsl : 0 ≤ sh.cs.slopeBound) (hC₁ : 0 ≤ sh.cs.C₁)
    (hQ : 0 < costlQ ε N) : MixedLocalHypZ sh fr ε N (costsEmpty sh.ost) where
  mass_le := by simp only [costsEmpty, Finset.univ_eq_empty, Finset.sum_empty]; exact hmB
  root ι := ι.elim0
  affine ι := ι.elim0
  dir := ⟨∅, by
    simp only [Finset.sum_empty]
    exact mul_nonneg hsl (Real.rpow_nonneg hQ.le _), fun ι => ι.elim0⟩
  offset j _ _ b ℓ h0 _ := by
    unfold costlOffsetMass
    simp only [costsEmpty, Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg hC₁ (add_nonneg h0 (Real.rpow_nonneg hQ.le _))

/-! ## The reserved-row law at `D₀ u` and the slope mass -/

/-- The reserved-row law of the weight `mixedsW` (from `mixeds_mean`, `cw = 1`). -/
theorem mixeds_rowWeight_law (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g 1 s lset α mm N (mixedK r s) y →
      ∀ D₀ : ℕ, 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
      ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U →
      ∀ a : CSampResv g 1 s lset → ℤ, (∀ R, |(a R : ℝ)| ≤ N ^ ((4 + 2 * r : ℕ) : ℝ)) →
        ‖cupMean U (fun u => (mixedsW g s lset 1 N D₀ α mm y u : ℂ) *
            GelfondSarnak.e (csmp2ResVal α mm a y * u)) - (if a = 0 then 1 else 0)‖ ≤
          N ^ (-(20 * (mixedK r s : ℝ))) := by
  obtain ⟨N₀, h⟩ := mixeds_mean r s hs
  refine ⟨N₀, fun N hN g hg lset α mm y hind D₀ hD1 hD U hU a ha => ?_⟩
  have h1 := h N hN g hg lset α mm y hind D₀ hD1 hD U hU 1 (Or.inl rfl) a ha
  rw [csamp_intervalMean_one] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 3
  funext u
  rw [eR_eq_e]
  congr 2
  unfold csmp2ResVal
  ring

/-- Small values of `u θ` under the weight `mixedsW` (copy of `PisotNumeration.csmp2_weighted_small`). -/
theorem mixeds_weighted_small (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g 1 s lset α mm N (mixedK r s) y →
      ∀ D₀ : ℕ, 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
      ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → ∀ a : CSampResv g 1 s lset → ℤ, a ≠ 0 →
      ∀ Hn : ℕ, 1 ≤ Hn → (∀ (h : ℤ), |h| ≤ Hn → ∀ R, |((h * a R : ℤ) : ℝ)| ≤
        N ^ ((4 + 2 * r : ℕ) : ℝ)) →
      ∀ ρt : ℝ, 0 < ρt → ρt ≤ 1 / 2 →
        cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm y u *
          (if circleNorm (u * csmp2ResVal α mm a y) < ρt / 2 then 1 else 0)) ≤
          4 * (ρt + 2 * N ^ (-(20 * (mixedK r s : ℝ))) + 2 / (ρt * Hn)) := by
  obtain ⟨N₁, hlaw⟩ := mixeds_rowWeight_law r s hs
  have hK1 : (1 : ℝ) ≤ mixedK r s := by exact_mod_cast (mixeds_K_facts r s).2.1
  have ev := (Filter.eventually_ge_atTop N₁).and <| (Filter.eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le 2 (p := -(20 * (mixedK r s : ℝ))) (q := 0) (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N₀, fun N hN g hg lset α mm y hind D₀ hD1 hD U hU a ha0 Hn hH hha ρt hρ hρ2 => ?_⟩
  obtain ⟨hN1', hN1, e1⟩ := hN₀ N hN
  rw [Real.rpow_zero] at e1
  set η : ℝ := N ^ (-(20 * (mixedK r s : ℝ))) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη2 : η ≤ 1 / 2 := by linarith
  set w : ℤ → ℝ := fun u => mixedsW g s lset 1 N D₀ α mm y u with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => mixedsW_nonneg (by norm_num) (by linarith) _ _ _ _ _
  -- the mean weight
  have hS := hlaw N hN1' g hg lset α mm y hind D₀ hD1 hD U hU 0
    (fun R => by simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity)
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, csmp2ResVal,
    GelfondSarnak.e_zero, mul_one, ite_true] at hS
  rw [csamp_cupMean_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hS
  have hSlo : 1 / 2 ≤ cupRealMean U w := by have := (abs_le.mp hS).1; linarith
  have hShi : cupRealMean U w ≤ 2 := by have := (abs_le.mp hS).2; linarith
  have hSpos : 0 < cupRealMean U w := by linarith
  set p := csmp2WLaw U w hw0 hSpos
  set θ : ℝ := csmp2ResVal α mm a y with hθ
  have hmode : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖p.complex (fun n => GelfondSarnak.e ((k : ℝ) * (((n : ℕ) : ℤ) * θ)))‖ ≤ 2 * η := by
    intro k hk hkH
    have hka : (fun R => k * a R) ≠ 0 := by
      intro h0
      apply ha0
      funext R
      have := congrFun h0 R
      simpa [hk] using this
    have h := hlaw N hN1' g hg lset α mm y hind D₀ hD1 hD U hU (fun R => k * a R)
      (fun R => hha k hkH R)
    simp only [hka, ↓reduceIte, sub_zero] at h
    have hval : csmp2ResVal α mm (fun R => k * a R) y = k * θ := by
      rw [hθ]; unfold csmp2ResVal; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_; push_cast; ring
    rw [hval] at h
    have hc := csmp2WLaw_complex U w hw0 hSpos
      (fun n => GelfondSarnak.e ((k : ℝ) * ((n : ℝ) * θ)))
    have hc' : p.complex (fun n => GelfondSarnak.e ((k : ℝ) * (((n : ℕ) : ℤ) * θ))) =
        cupMean U (fun n => (w n : ℂ) * GelfondSarnak.e ((k : ℝ) * ((n : ℝ) * θ))) /
          (cupRealMean U w : ℂ) := by
      rw [← hc]
    rw [hc', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos,
      div_le_iff₀ hSpos]
    have heq : (fun n : ℤ => (w n : ℂ) * GelfondSarnak.e ((k : ℝ) * ((n : ℝ) * θ))) =
        fun n : ℤ => (w n : ℂ) * GelfondSarnak.e ((k * θ) * n) := by
      funext n; congr 2; ring
    rw [heq]
    calc _ ≤ η := h
      _ ≤ 2 * η * (1 / 2) := by linarith
      _ ≤ 2 * η * cupRealMean U w := by gcongr
  have hcnt := csmp2_law_count p (fun n => (((n : ℕ) : ℤ) : ℝ) * θ) hρ hρ2 Hn hH (by positivity)
    hmode
  have hr := csmp2WLaw_real U w hw0 hSpos
    (fun n => if circleNorm ((n : ℝ) * θ) < ρt / 2 then 1 else 0)
  have hr' : p.real (fun n => if circleNorm ((((n : ℕ) : ℤ) : ℝ) * θ) < ρt / 2 then 1 else 0) =
      cupRealMean U (fun n => w n * if circleNorm ((n : ℝ) * θ) < ρt / 2 then 1 else 0) /
        cupRealMean U w := by
    rw [← hr]
  rw [hr', div_le_iff₀ hSpos] at hcnt
  have hb : 0 ≤ 2 * (ρt + 2 * η + 2 / (ρt * Hn)) := by positivity
  calc cupRealMean U (fun n => w n * if circleNorm ((n : ℝ) * θ) < ρt / 2 then 1 else 0)
      ≤ 2 * (ρt + 2 * η + 2 / (ρt * Hn)) * cupRealMean U w := hcnt
    _ ≤ 2 * (ρt + 2 * η + 2 / (ρt * Hn)) * 2 := by gcongr
    _ = 4 * (ρt + 2 * η + 2 / (ρt * Hn)) := by ring

open Classical in
/-- The slope mass for a family of arrays (copy of `PisotNumeration.csmp2_slope_mass` for `mixedsW`). -/
theorem mixeds_slope_mass (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ)
      (mm : Fin g → ℤ) (Jg : Finset ℤ),
      (∀ y ∈ Jg, CSampRowIndep g 1 s lset α mm N (mixedK r s) y) →
      ∀ D₀ : ℕ, 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
      ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → ∀ {τ : Type} (T : Finset τ)
      (arr : τ → CSampResv g 1 s lset → ℤ), (∀ t ∈ T, arr t ≠ 0) →
      ∀ Hn : ℕ, 1 ≤ Hn → (∀ t ∈ T, ∀ h : ℤ, |h| ≤ Hn → ∀ R, |((h * arr t R : ℤ) : ℝ)| ≤
        N ^ ((4 + 2 * r : ℕ) : ℝ)) →
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
        ∑ y ∈ Jg, cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm (y : ℝ) u *
          (if ∃ t ∈ T, circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < γ then 1 else 0)) ≤
          Jg.card * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (mixedK r s : ℝ))) +
            1 / (γ * Hn)))) := by
  obtain ⟨N₁, hsm⟩ := mixeds_weighted_small r s hs
  refine ⟨max N₁ 1, fun N hN g hg lset α mm Jg hind D₀ hD1 hD U hU τ T arr harr Hn hH hbd γ hγ
    hγ4 => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  have hw0 : ∀ u, 0 ≤ mixedsW g s lset 1 N D₀ α mm (y : ℝ) u := fun u =>
    mixedsW_nonneg (by norm_num) (by linarith) _ _ _ _ _
  calc cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm (y : ℝ) u *
        (if ∃ t ∈ T, circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < γ then 1 else 0))
      ≤ cupRealMean U (fun u => ∑ t ∈ T, mixedsW g s lset 1 N D₀ α mm (y : ℝ) u *
          (if circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < (2 * γ) / 2 then 1 else 0)) := by
        refine csmp2_cupRealMean_mono fun u => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 u)
        split_ifs with hex
        · obtain ⟨t, ht, hlt⟩ := hex
          rw [← Finset.add_sum_erase _ _ ht]
          have : (2 * γ) / 2 = γ := by ring
          rw [this, if_pos hlt]
          have := Finset.sum_nonneg (s := T.erase t) (f := fun t =>
            (if circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < γ then (1 : ℝ) else 0))
            (fun t _ => by split_ifs <;> norm_num)
          linarith
        · exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
    _ = ∑ t ∈ T, cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm (y : ℝ) u *
          (if circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < (2 * γ) / 2 then 1 else 0)) :=
        csmp2_cupRealMean_sum U T _
    _ ≤ ∑ _t ∈ T, 4 * (2 * γ + 2 * N ^ (-(20 * (mixedK r s : ℝ))) + 2 / (2 * γ * Hn)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        exact hsm N (le_trans (le_max_left _ _) hN) g hg lset α mm (y : ℝ) (hind y hy) D₀ hD1 hD
          U hU (arr t) (harr t ht) Hn hH (hbd t ht) (2 * γ) (by positivity) (by linarith)
    _ = T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (mixedK r s : ℝ))) + 1 / (γ * Hn))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 2
        field_simp

end GelfondSarnak.LocalLaws
