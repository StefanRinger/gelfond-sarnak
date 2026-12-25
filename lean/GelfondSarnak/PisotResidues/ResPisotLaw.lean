import GelfondSarnak.PisotResidues.ResPisotAgree
import GelfondSarnak.PisotResidues.ResDigitPiece
import GelfondSarnak.PisotResidues.ResRank
import GelfondSarnak.PisotNumeration.CQuadBasic

/-!
# The resonance laws of the Pisot reading and of the quadratic reading

Paper, Proposition `c:pisot-resonance` (all parts except the last sentence on fixed moduli)
and Corollary `c:quadratic-resonance`.

* `rpis_piecewise`, `rquad_piecewise`: part (3), from `rd_piecewise` (greedy lower digits);
* `rpis_law`: `ResonanceLaw (pisotReading β B t₀) z_+` with the marker of `cTermTerminal_holds`
  (`c = 1`), and `rquad_law`: `ResonanceLaw (quadReading q.β B t₀) S` for positive norm;
* `cquadResonance_holds : CQuadResonanceStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem rpl_low_eq {B : CTermBox β} {t₀ : ℝ} {D₀ s w : ℕ} {x x' : Fin (dimP β) → ℝ}
    (hf : resFirst β B D₀ s w x = resFirst β B D₀ s w x')
    (hdg : ∀ j ≤ resFirst β B D₀ s w x,
      dg β (resRem β B t₀ D₀ s w x) j = dg β (resRem β B t₀ D₀ s w x') j) :
    resLowSum β B t₀ D₀ s w x = resLowSum β B t₀ D₀ s w x' ∧
      resLowDigit β B t₀ D₀ s w x 0 = resLowDigit β B t₀ D₀ s w x' 0 := by
  unfold resLowSum resLowDigit
  rw [← hf]
  exact ⟨sum_congr rfl fun i _ => hdg _ (by omega), hdg _ (by omega)⟩

/-- The Pisot reading is a function of the markers, the high lift and the lower digits. -/
theorem rpis_read_eq {B : CTermBox β} {t₀ : ℝ} {s w : ℕ} {x x' : Fin (dimP β) → ℝ}
    (hm : resMarkers β B (resonanceD β) s w x = resMarkers β B (resonanceD β) s w x')
    (hd : (resMarkers β B (resonanceD β) s w x).Nonempty →
      resFirst β B (resonanceD β) s w x = resFirst β B (resonanceD β) s w x' ∧
      resHigh β B t₀ (resonanceD β) s w x = resHigh β B t₀ (resonanceD β) s w x' ∧
      ∀ j ≤ resFirst β B (resonanceD β) s w x,
        dg β (resRem β B t₀ (resonanceD β) s w x) j =
          dg β (resRem β B t₀ (resonanceD β) s w x') j) :
    pisotReadZ β B t₀ s w x = pisotReadZ β B t₀ s w x' := by
  unfold pisotReadZ
  rw [← hm]
  by_cases hne : (resMarkers β B (resonanceD β) s w x).Nonempty
  · obtain ⟨hf, hh, hdg⟩ := hd hne
    obtain ⟨hls, -⟩ := rpl_low_eq hf hdg
    rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hne), hh,
      hls]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- The quadratic reading is a function of the markers, the high lift and the lower digits. -/
theorem rquad_read_eq {B : CTermBox β} {t₀ : ℝ} {s w : ℕ} {x x' : Fin (dimP β) → ℝ}
    (hm : resMarkers β B (2 * resonanceD β) s w x = resMarkers β B (2 * resonanceD β) s w x')
    (hd : (resMarkers β B (2 * resonanceD β) s w x).Nonempty →
      resFirst β B (2 * resonanceD β) s w x = resFirst β B (2 * resonanceD β) s w x' ∧
      resHigh β B t₀ (2 * resonanceD β) s w x = resHigh β B t₀ (2 * resonanceD β) s w x' ∧
      ∀ j ≤ resFirst β B (2 * resonanceD β) s w x,
        dg β (resRem β B t₀ (2 * resonanceD β) s w x) j =
          dg β (resRem β B t₀ (2 * resonanceD β) s w x') j) :
    quadReadW β B t₀ s w x = quadReadW β B t₀ s w x' := by
  unfold quadReadW
  rw [← hm]
  by_cases hne : (resMarkers β B (2 * resonanceD β) s w x).Nonempty
  · obtain ⟨hf, hh, hdg⟩ := hd hne
    obtain ⟨hls, hl0⟩ := rpl_low_eq hf hdg
    rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hne), hh,
      hls, hl0]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- (3) for the Pisot reading. -/
theorem rpis_piecewise (hP : IsPisot β) (B : CTermBox β) (t₀ : ℝ) (Cβc : ℕ) (Csize : ℝ)
    (hsize : ∀ (R : ℕ) a U, ResRep β 1 (resonanceD β) Cβc R a U →
      ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) :
    ResPiecewise (pisotReading β B t₀) Cβc := by
  intro P hPint hP1 j
  set Amax : ℝ := ∑ l : Fin P.natDegree, |((resRowA P j l : ℤ) : ℝ)| with hAmax
  have hAmax0 : 0 ≤ Amax := by positivity
  have hAb : ∀ l, |((resRowA P j l : ℤ) : ℝ)| ≤ Amax := fun l =>
    Finset.single_le_sum (f := fun l => |((resRowA P j l : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  obtain ⟨C, hC⟩ := rd_piecewise hP (resonanceD β) B t₀ P.natDegree Csize Amax hAmax0
  refine ⟨C, fun w hw a U hrep b u => ⟨?_, ?_⟩⟩
  · exact hC w hw a U (hsize _ a U hrep) (resRowA P j) hAb
      (resM β (resonanceD β) Cβc (cTermR β P.natDegree w)) (intEval P (u + j) + b j)
      (intEval P j + b j) (fun x => (((pisotReadZ β B t₀ P.natDegree w x).val : ℕ) : ℂ))
      (fun x x' hm hd => by rw [rpis_read_eq hm hd])
  · refine rg_pw_of_det (hC w hw a U (hsize _ a U hrep) (resRowA P j) hAb
      (resM β (resonanceD β) Cβc (cTermR β P.natDegree w)) (intEval P (u + j) + b j)
      (intEval P j + b j)
      (fun x => if (resMarkers β B (resonanceD β) P.natDegree w x).Nonempty then (1 : ℂ) else 0)
      (fun x x' hm _ => by simp only [hm])) fun t t' h => ?_
    exact rres_ite_of_iff (rres_ite_iff h)

/-- (3) for the quadratic reading. -/
theorem rquad_piecewise (hP : IsPisot β) (B : CTermBox β) (t₀ : ℝ) (Cβc : ℕ) (Csize : ℝ)
    (hsize : ∀ (R : ℕ) a U, ResRep β 1 (2 * resonanceD β) Cβc R a U →
      ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) :
    ResPiecewise (quadReading β B t₀) Cβc := by
  intro P hPint hP1 j
  set Amax : ℝ := ∑ l : Fin P.natDegree, |((resRowA P j l : ℤ) : ℝ)| with hAmax
  have hAmax0 : 0 ≤ Amax := by positivity
  have hAb : ∀ l, |((resRowA P j l : ℤ) : ℝ)| ≤ Amax := fun l =>
    Finset.single_le_sum (f := fun l => |((resRowA P j l : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  obtain ⟨C, hC⟩ := rd_piecewise hP (2 * resonanceD β) B t₀ P.natDegree Csize Amax hAmax0
  refine ⟨C, fun w hw a U hrep b u => ⟨?_, ?_⟩⟩
  · exact hC w hw a U (hsize _ a U hrep) (resRowA P j) hAb
      (resM β (2 * resonanceD β) Cβc (cTermR β P.natDegree w)) (intEval P (u + j) + b j)
      (intEval P j + b j) (fun x => (((quadReadW β B t₀ P.natDegree w x).val : ℕ) : ℂ))
      (fun x x' hm hd => by rw [rquad_read_eq hm hd])
  · refine rg_pw_of_det (hC w hw a U (hsize _ a U hrep) (resRowA P j) hAb
      (resM β (2 * resonanceD β) Cβc (cTermR β P.natDegree w)) (intEval P (u + j) + b j)
      (intEval P j + b j)
      (fun x => if (resMarkers β B (2 * resonanceD β) P.natDegree w x).Nonempty then (1 : ℂ)
        else 0)
      (fun x x' hm _ => by simp only [hm])) fun t t' h => ?_
    exact rres_ite_of_iff (rres_ite_iff h)

/-- Paper: c:pisot-resonance, the common-torus resonance law (1)–(6) of the reading of
`z_+(v) (mod D)` (scale `c = 1`, cover `D₀ = D`), with the marker of `cTermTerminal_holds`. -/
theorem rpis_law (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) :
    ∃ (B : CTermBox β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv β ∧
      ResonanceLaw (pisotReading β B t₀) (fun v => (pisotScore β 1 v : ℤ)) := by
  have hβZ' : ∀ m : ℤ, β ≠ m := fun m h => hβZ m h.symm
  have hD := calg_resonanceD_pos hP
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, ht₀, -, -, -, hterm⟩ :=
    cTermTerminal_holds Barge.weakFiniteness_holds β hP 1 one_pos
  refine ⟨B, t₀, hε, ht₀, ?_⟩
  have hc1 : ∃ x : Fld β, (x : ℝ) = (pisotReading β B t₀).c := ⟨1, by simp [pisotReading]⟩
  obtain ⟨Cβc, Csize, hC, hrep, hsize, hpt⟩ :=
    rs_rayTori hP hβZ' (pisotReading β B t₀) hc1 one_pos hD
  have htor := rpis_torus hP B ht₀
  have hag := rpis_agrees hP B t₀ (by
    obtain ⟨w₀, h⟩ := hterm 1
    exact ⟨w₀, fun s w hw D hD v l hl hm =>
      ⟨((h s w hw D hD v).1 l hl hm).1, ((h s w hw D hD v).1 l hl hm).2.1⟩⟩)
  have hpw := rpis_piecewise hP B t₀ Cβc Csize hsize
  have hfail := rs_failure Barge.weakFiniteness_holds hP hβZ' (pisotReading β B t₀) hc1 one_pos
    hD B hε (fun s w x => Iff.rfl)
  have hform := res_formula_gen _ _ Cβc hP hβZ' hD hD hC hpt htor hag hpw hfail
  exact ⟨Cβc, hC, hrep, htor, hag, hpw, hfail, hform,
    res_limits_gen _ _ Cβc hP hβZ' hD hD hC hrep hpt htor hag hpw hfail hform⟩

/-- Paper: c:quadratic-resonance, the common-torus resonance law (1)–(6) of the reading
`W_w = 2Z_w − e_0 (mod 2(a − 2))` of `S` (scale `c = 1`, cover `D₀ = 2D`), positive norm. -/
theorem rquad_law (q : CQuadData) [Fact (IsIntegral ℤ q.β)] (hσ : q.σ = 1) :
    ∃ (B : CTermBox q.β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv q.β ∧
      ResonanceLaw (quadReading q.β B t₀) (cquadS q.β) := by
  have hP : IsPisot q.β := q.isPisot
  have hβZ' : ∀ m : ℤ, q.β ≠ m := fun m h => q.nonint m h.symm
  have hD := calg_resonanceD_pos hP
  have hD2 : 0 < 2 * resonanceD q.β := by omega
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, ht₀, -, -, -, hterm⟩ :=
    cTermTerminal_holds Barge.weakFiniteness_holds q.β hP 1 one_pos
  refine ⟨B, t₀, hε, ht₀, ?_⟩
  have hc1 : ∃ x : Fld q.β, (x : ℝ) = (quadReading q.β B t₀).c := ⟨1, by simp [quadReading]⟩
  obtain ⟨Cβc, Csize, hC, hrep, hsize, hpt⟩ :=
    rs_rayTori hP hβZ' (quadReading q.β B t₀) hc1 one_pos hD2
  have htor := rquad_torus hP B ht₀
  have hag := rquad_agrees q hσ hP B t₀ (by
    obtain ⟨w₀, h⟩ := hterm 1
    exact ⟨w₀, fun s w hw D hD v l hl hm =>
      ⟨((h s w hw D hD v).1 l hl hm).1, ((h s w hw D hD v).1 l hl hm).2.1⟩⟩)
  have hpw := rquad_piecewise hP B t₀ Cβc Csize hsize
  have hfail := rs_failure Barge.weakFiniteness_holds hP hβZ' (quadReading q.β B t₀) hc1 one_pos
    hD2 B hε (fun s w x => Iff.rfl)
  have hform := res_formula_gen _ _ Cβc hP hβZ' hD2 hD2 hC hpt htor hag hpw hfail
  exact ⟨Cβc, hC, hrep, htor, hag, hpw, hfail, hform,
    res_limits_gen _ _ Cβc hP hβZ' hD2 hD2 hC hrep hpt htor hag hpw hfail hform⟩

/-- Paper: Corollary c:quadratic-resonance. -/
theorem cquadResonance_holds : CQuadResonanceStatement := fun q _ hσ =>
  ⟨q.resonanceD_eq, rquad_law q hσ⟩

end GelfondSarnak.PisotResidues
