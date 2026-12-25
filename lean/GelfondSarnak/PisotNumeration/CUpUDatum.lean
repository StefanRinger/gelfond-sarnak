import GelfondSarnak.PisotNumeration.CUpUConcl

/-!
# C:upper-tree for one datum of the tree branch

Paper: c:upper-tree. Under the numerical conditions (`NumOK`, `LeafOK`, the leaf character,
the leaf scale window and the three final inequalities) the conclusion of c:upper-tree holds for
the leaf system of a datum, with `c = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

/-- The insertion error. -/
def etaI (Yh : ℝ) : ℝ := (p.P + 1) * (4 * p.n * Yh * D.N ^ (-(minimumGamma p.fixed / 2)))

/-- Paper: c:upper-tree. The conclusion for one datum of the tree branch. -/
theorem datum (d₀ T : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (R : D.ι → ℕ)
    (f : D.ι → Fin p.nS → (Fin p.d → ℝ) → ℂ) (C : ℝ) {Yh : ℝ}
    (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hband : CUpBandHypothesis D.grp D.fam D.ht D.v D.N D.Q D.C₀ D.CA p.Lstar)
    (hP : ∀ g j, (D.P g j).natDegree ≤ p.s ∧ (D.P g j).coeff p.s = D.Cl g)
    (hR₀ : 1 ≤ D.R₀) (hR₀N : (D.R₀ : ℝ) ≤ D.N ^ (76 / 100 : ℝ)) (hT1 : 1 ≤ T)
    (htw : tw.totalDegree ≤ d₀)
    (hf : ∀ b j, CUpGridFunction p.d (R b) (f b j) ∧ ∀ y, ‖f b j y‖ ≤ 1)
    (H : D.NumOK Yh) (hYb : ∀ e, 2 * (D.Yl F₀ e : ℝ) ≤ Yh) (hTY : (T : ℝ) ≤ Yh)
    (HL : D.LeafOK τL F₀ d₀ R T) (hchar : p.CharEv F₀ D.Q)
    (hinhQ : ∀ e, D.Q ^ (p.Fl F₀ e : ℝ) ≤ D.N ^ τL e ∧ D.N ^ τL e ≤ D.Q ^ (3 * (p.Fl F₀ e : ℝ)))
    (hC : 1 ≤ C) (h4 : (p.n : ℝ) * (D.N ^ (177 / 100 : ℝ) * Yh) ≤ D.N ^ 2)
    (hη : D.etaI Yh ≤ C * D.Q ^ (-5 : ℝ))
    (hfin : (2 : ℝ) ^ (D.leafSys τL F₀).AT d₀ * 2 ^ (2 ^ (D.leafSys τL F₀).AT d₀) * D.etaI Yh +
      (D.leafSys τL F₀).K * ((D.leafSys τL F₀).Zf d₀ * D.errLv τL F₀ d₀ R) ≤ C * D.Q ^ (-1 : ℝ)) :
    UpperTreeConclusion p.s ((D.leafSys τL F₀).AT d₀) (D.leafSys τL F₀).B D.N D.Q C 1 T D.dst
      D.R₀ tw D.P D.grp D.v f D.αC := by
  have hN0 : 0 < D.N := by linarith
  have hY1 := H.hY1
  have hYl : ∀ e, (D.Yl F₀ e : ℝ) ≤ Yh := fun e => by
    have := hYb e; have : (0 : ℝ) ≤ D.Yl F₀ e := by positivity
    linarith
  have hht := hband.1
  have hcl := D.claims τL hN0 hR hroot (fun i => D.rep_ok hband i) hP
    (D.budget τL hR hroot H (Ybd := fun e => 2 * (D.Yl F₀ e : ℝ)) hYb hTY)
  have hins := D.hins τL F₀ hN hR hroot hR₀ hR₀N hY1 hYl
  have hη0 : 0 ≤ D.etaI Yh := by unfold etaI; positivity
  refine (D.leafSys τL F₀).leaf_conclusion d₀ (D.data T tw f) p.s R (D.sig R)
    (fun e => D.delta (p.leafNode e)) (D.errLv τL F₀ d₀ R) D.N D.Q C 1 D.R₀ D.αC
    (fun b => D.xv b.1 0) (D.etaI Yh) (fun b j y => (hf b j).2 y) (fun b j => (hf b j).1)
    (fun f' hg hu => D.hyp τL F₀ d₀ T tw R hT1 htw (fun g j => (hP g j).1) hht hcl HL f' hg hu)
    ?h1 ?h2 ?h3 ?h4 ?h5 ?h6 hins hη0 hfin
  case h1 =>
    intro φ
    show ((D.leafSys τL F₀).intLaw.prod (D.leafSys τL F₀).leafLaw).real
      (fun b => φ (D.xv b.1 0)) = _
    rw [FiniteLaw.prod_real]
    simp only [FiniteLaw.real_const]
    have hb := D.chain_base τL (fun _ => 0) (fun z => ((φ z : ℝ) : ℂ))
    have h0 : ∀ ι0, D.Gc τL (fun _ => 0) ι0 0 = D.xv ι0 0 := fun ι0 => D.Gc_zero τL _ ι0
    simp_rw [h0] at hb
    rw [cupU_cupMean_ofReal, D.Xr_zero hN] at hb
    have := congrArg Complex.re hb
    rw [FiniteLaw.complex_re] at this
    have key : D.intLaw.real (fun i => φ (D.xv i 0)) = cupRealMean ⌊D.N ^ 2⌋₊ φ := by
      simpa using this
    exact key
  case h2 =>
    intro E
    have h := hins (fun z => ((E.indicator 1 z : ℝ) : ℂ)) (fun z => by
      by_cases hz : z ∈ E <;> simp [hz])
    rw [cupU_cupMean_ofReal] at h
    show |((D.leafSys τL F₀).intLaw.prod (D.leafSys τL F₀).leafLaw).real
      (fun b => E.indicator 1 ((D.leafSys τL F₀).Xp b)) -
        cupRealMean ⌊D.N ^ 2⌋₊ (E.indicator 1)| ≤ C * D.Q ^ (-5 : ℝ)
    have hre : (((D.leafSys τL F₀).intLaw.prod (D.leafSys τL F₀).leafLaw).complex
        (fun b => ((E.indicator 1 ((D.leafSys τL F₀).Xp b) : ℝ) : ℂ)) -
          ((cupRealMean ⌊D.N ^ 2⌋₊ (E.indicator 1) : ℝ) : ℂ)).re =
        ((D.leafSys τL F₀).intLaw.prod (D.leafSys τL F₀).leafLaw).real
          (fun b => E.indicator 1 ((D.leafSys τL F₀).Xp b)) -
          cupRealMean ⌊D.N ^ 2⌋₊ (E.indicator 1) := by
      rw [Complex.sub_re, FiniteLaw.complex_re, Complex.ofReal_re]
      simp only [Complex.ofReal_re]
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans (h.trans hη)
  case h3 =>
    intro b _
    obtain ⟨ι0, ω⟩ := b
    refine ⟨?_, fun k => ?_⟩
    · show (D.leafSys τL F₀).Xp (ι0, ω) ≡ D.xv ι0 0 [ZMOD (D.R₀ : ℤ)]
      rw [D.leafXp τL F₀ (ι0, ω)]
      unfold Xp
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
      simp only [add_sub_cancel_left]
      exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (D.Dn_dvd τL _ i) _)
    · exact dvd_mul_of_dvd_left (D.Dn_dvd τL _ _) _
  case h4 =>
    intro ι0 _ u hu
    have hu' : ∀ e, |(u e : ℝ)| ≤ Yh := by
      intro e
      have h1 := hu e
      have h2 := HL.hshift e
      have h3 : (1 * (D.leafSys τL F₀).na d₀ e * D.Bl F₀ e : ℕ) ≤ D.Yl F₀ e := h2
      have h5 : ((1 * (D.leafSys τL F₀).na d₀ e * D.Bl F₀ e : ℕ) : ℝ) ≤ D.Yl F₀ e := by
        exact_mod_cast h3
      have h6 : (1 : ℝ) ≤ D.Yl F₀ e := by exact_mod_cast D.Yl_pos F₀ e
      have hlo : (1 : ℝ) - ((1 * (D.leafSys τL F₀).na d₀ e * D.Bl F₀ e : ℕ) : ℝ) ≤ u e := by
        exact_mod_cast h1.1
      have hhi : (u e : ℝ) ≤ (D.Yl F₀ e : ℝ) +
          ((1 * (D.leafSys τL F₀).na d₀ e * D.Bl F₀ e : ℕ) : ℝ) := by
        exact_mod_cast h1.2
      have := hYb e
      rw [abs_le]; constructor <;> linarith
    have := D.point_le τL hN hR hroot hR₀ hR₀N ι0 u hY1 hu' h4
    rw [D.Xp_split τL ι0 u] at this
    exact this
  case h5 =>
    intro hs1; have := p.hs; omega
  case h6 =>
    intro e ι0 _
    have hinh := D.Dn_inherited τL hR hroot ι0 (p.leafNode e)
    rw [p.tau_leaf τL e] at hinh
    exact D.leaf_charProp τL F₀ hchar HL.hQ2 hC e ι0
      (cupU_radix hN (by linarith [HL.hQ2]) p.hd (hinhQ e).1 (hinhQ e).2 hinh)

end CUpUDat

end GelfondSarnak.PisotNumeration
