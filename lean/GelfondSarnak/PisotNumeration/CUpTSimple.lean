import GelfondSarnak.PisotNumeration.CUpTLeafConcl
import GelfondSarnak.Probability.CoordinatePool

/-!
# The branch with one leaf

Paper: c:upper-tree, the branch `s = 1` (and the degenerate case `d = 0`): one leaf
`y = x ∈ [⌊N²⌋]`, no internal variables, `X' = x`, steps `D = R₀`, draws in `[0, ⌊N⌋)` with the
degree-one laws of c:upper-draw-character.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

theorem cupT_cupRealMean_eq (T : ℕ) (hT : 0 < T) (F : ℤ → ℝ) :
    letI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    cupRealMean T F = (FiniteLaw.uniform (Fin T)).real (fun t => F ((t.val : ℤ) + 1)) := by
  letI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have h := cupT_cupMean_eq T hT (fun z => (F z : ℂ))
  have h2 : (cupMean T (fun z => (F z : ℂ))) = ((cupRealMean T F : ℝ) : ℂ) := by
    unfold cupMean cupRealMean; push_cast; rfl
  have h3 : (FiniteLaw.uniform (Fin T)).complex (fun t => (F ((t.val : ℤ) + 1) : ℂ)) =
      (((FiniteLaw.uniform (Fin T)).real (fun t => F ((t.val : ℤ) + 1)) : ℝ) : ℂ) := by
    unfold FiniteLaw.complex FiniteLaw.real; push_cast; rfl
  rw [h2, h3] at h
  exact_mod_cast h

theorem cupT_hasse_one_eval {P : Polynomial ℝ} (hP : P.natDegree ≤ 1) (z : ℝ) :
    (Polynomial.hasseDeriv 1 P).eval z = P.coeff 1 := by
  rw [Polynomial.hasseDeriv_one']
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
  simp

/-- The leaf system with one leaf. -/
def cupTSimpleLeaf (ι : Type) [Fintype ι] (nS N2 B : ℕ) (hN2 : 0 < N2) (hB : 0 < B) (R₀ : ℕ)
    (lw : ι → FiniteLaw (Fin B)) (b0 : ι) : CUpTLeaf ι nS where
  K := 1
  hK := le_rfl
  Int := PUnit
  intLaw := FiniteLaw.dirac PUnit.unit
  Y := fun _ => N2
  hY := fun _ => hN2
  Bl := fun _ => B
  B := B
  hBl := fun _ => le_rfl
  hB := hB
  Xint := fun _ => 0
  S := fun _ _ => 1
  r := fun _ => R₀
  leafOf := fun _ => 0
  lawOf := fun _ b _ _ _ => lw b
  tlaw := fun _ _ => lw b0

/-- The leaf parameter of the branch with one leaf. -/
def cupTSimpleSigma (Q : ℝ) (Rb : ℕ) : ℝ := 1 / (Rb : ℝ) + 2 * (Q ^ 24)⁻¹ * Rb

theorem cupTSimpleSigma_le_one {Q : ℝ} (hQ : 2 ≤ Q) {Rb : ℕ} (hR : 4 ≤ Rb)
    (hRQ : (Rb : ℝ) ≤ 2 * Q ^ 10) : cupTSimpleSigma Q Rb ≤ 1 := by
  unfold cupTSimpleSigma
  have hR4 : (4 : ℝ) ≤ Rb := by exact_mod_cast hR
  have h1 : 1 / (Rb : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hR4
  have hQpos : 0 < Q := by linarith
  have hQ14 : (2 : ℝ) ^ 14 ≤ Q ^ 14 := pow_le_pow_left₀ (by norm_num) hQ 14
  have h24 : Q ^ 24 = Q ^ 14 * Q ^ 10 := by ring
  have h2 : 2 * (Q ^ 24)⁻¹ * Rb ≤ 4 / Q ^ 14 := by
    rw [h24, mul_inv, div_eq_mul_inv]
    have hQ10 : 0 < Q ^ 10 := by positivity
    have : (Rb : ℝ) * (Q ^ 10)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hQ10]; linarith
    have hQ14' : 0 < (Q ^ 14)⁻¹ := by positivity
    calc 2 * ((Q ^ 14)⁻¹ * (Q ^ 10)⁻¹) * (Rb : ℝ) = 2 * (Q ^ 14)⁻¹ * ((Rb : ℝ) * (Q ^ 10)⁻¹) := by
          ring
      _ ≤ 2 * (Q ^ 14)⁻¹ * 2 := by gcongr
      _ = 4 * (Q ^ 14)⁻¹ := by ring
  have h3 : 4 / Q ^ 14 ≤ 4 / 2 ^ 14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ14
  have h4 : (4 : ℝ) / 2 ^ 14 ≤ 3 / 4 := by norm_num
  linarith

/-- Paper: c:upper-tree, the branch with one leaf (`s = 1`, or `d = 0`), for one datum, with
the degree-one laws `lw b` (of c:upper-draw-character) as input. -/
theorem cupT_simple_conclusion {ι : Type} [Fintype ι] [Nonempty ι] {ng nS d dstar : ℕ}
    (s d₀ : ℕ) (N Q C c : ℝ) (Dt : CUpTData ι ng nS d) (R : ι → ℕ) (Cl : Fin ng → ℝ) (R₀ : ℕ)
    (αC : Fin dstar → ℝ) (hsd : s = 1 ∨ d = 0) (hs : 1 ≤ s) (hN2 : 0 < ⌊N ^ 2⌋₊)
    (hB : 0 < ⌊N⌋₊) (hQ : 2 ≤ Q) (hR₀ : 0 < R₀) (hC : 0 ≤ C) (hT : 0 < Dt.T)
    (htw : Dt.tw.totalDegree ≤ d₀)
    (hP : ∀ i j, (Dt.P i j).natDegree ≤ s ∧ (Dt.P i j).coeff s = Cl i)
    (hf : ∀ b j y, ‖Dt.f b j y‖ ≤ 1) (hgrid : ∀ b j, CUpGridFunction d (R b) (Dt.f b j))
    (hR : ∀ b, 4 ≤ R b) (hRQ : ∀ b, (R b : ℝ) ≤ 2 * Q ^ 10)
    (hRL : ∀ b, R b ^ 6 * (R₀ * ⌊N⌋₊) ≤ ⌊N ^ 2⌋₊)
    (hmargin : 1 + ((cupTA (Fintype.card ι * nS) d₀ 0 : ℝ) + 1) * ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) ≤
      ⌊N ^ 2⌋₊)
    (hshift : R₀ * cupTA (Fintype.card ι * nS) d₀ 0 * ⌊N⌋₊ ≤ ⌊N ^ 2⌋₊)
    (lw : ι → FiniteLaw (Fin ⌊N⌋₊))
    (hlw : s = 1 → ∀ b (p p' : Fin ⌊N⌋₊), 0 < (lw b).weight p → 0 < (lw b).weight p' → ∀ m,
      circleNorm (((p.val : ℝ) - p'.val) * ((R₀ : ℝ) * (Cl (Dt.grp b) * Dt.v b m))) ≤
        2 * (Q ^ 24)⁻¹)
    (hchar : ∀ b, CUpTLeaf.CharProp s Q (C * Q ^ (-20 : ℝ)) αC (lw b) (1 * R₀))
    (herr : (2 : ℝ) ^ cupTA (Fintype.card ι * nS) d₀ 0 *
      2 ^ (2 ^ cupTA (Fintype.card ι * nS) d₀ 0) *
      (((2 : ℝ) ^ 0 * nS) * ∑ b, (2 : ℝ) ^ (cupTA (Fintype.card ι * nS) d₀ 0 - 1) *
        (2 * (d * (80 * ((s : ℝ) + 1) * cupTSimpleSigma Q (R b)))) +
        vdError (cupTA (Fintype.card ι * nS) d₀ 0) (R₀ * ⌊N⌋₊) ⌊N ^ 2⌋₊) ≤ C * Q ^ (-c)) :
    UpperTreeConclusion s (cupTA (Fintype.card ι * nS) d₀ 0) ⌊N⌋₊ N Q C c Dt.T Dt.dst R₀ Dt.tw
      Dt.P Dt.grp Dt.v Dt.f αC := by
  obtain ⟨b0⟩ := (inferInstance : Nonempty ι)
  let L := cupTSimpleLeaf ι nS ⌊N ^ 2⌋₊ ⌊N⌋₊ hN2 hB R₀ lw b0
  let A := cupTA (Fintype.card ι * nS) d₀ 0
  have hK : ∀ e : Fin L.K, e.val = 0 := fun e => by have := e.isLt; change e.val < 1 at this; omega
  have hna : ∀ e : Fin L.K, L.na d₀ e = A := by
    intro e; rw [hK e]; rfl
  have hoff : ∀ e : Fin L.K, L.off d₀ e = 0 := by
    intro e; rw [hK e]; rfl
  have hAT : L.AT d₀ = A := by
    show cupTOff (Fintype.card ι * nS) d₀ 1 = A
    rw [cupTOff_succ]; simp [cupTOff, A]
  let σ : Fin L.K → ι → ℝ := fun _ b => cupTSimpleSigma Q (R b)
  let errL : ℝ := ((2 : ℝ) ^ 0 * nS) * ∑ b, (2 : ℝ) ^ (A - 1) *
    (2 * (d * (80 * ((s : ℝ) + 1) * cupTSimpleSigma Q (R b)))) +
    vdError A (R₀ * ⌊N⌋₊) ⌊N ^ 2⌋₊
  haveI : Nonempty (Fin ⌊N ^ 2⌋₊) := ⟨⟨0, hN2⟩⟩
  have hsum1 : ∀ F : Fin L.K → ℤ, ∑ e, F e = F ⟨0, L.hK⟩ := fun F =>
    Finset.sum_eq_single _ (fun e _ he => absurd (Fin.ext (hK e)) he) (by simp)
  have hyv : ∀ bs : L.Base, L.Xp bs = (bs.2 ⟨0, L.hK⟩).val + 1 := by
    intro bs
    unfold CUpTLeaf.Xp
    rw [hsum1]
    change (0 : ℤ) + 1 * (((bs.2 ⟨0, L.hK⟩).val : ℤ) + 1) = _
    ring
  have hleafLaw : ∀ g : Fin ⌊N ^ 2⌋₊ → ℝ, (L.intLaw.prod L.leafLaw).real
      (fun bs => g (bs.2 ⟨0, L.hK⟩)) = (FiniteLaw.uniform (Fin ⌊N ^ 2⌋₊)).real g := by
    intro g
    rw [FiniteLaw.prod_real]
    exact (FiniteLaw.dirac_real PUnit.unit _).trans
      (FiniteLaw.independentPi_reader_real (fun _ => FiniteLaw.uniform (Fin ⌊N ^ 2⌋₊))
        (⟨0, L.hK⟩ : Fin L.K) g)
  have hleafLawC : ∀ g : Fin ⌊N ^ 2⌋₊ → ℂ, (L.intLaw.prod L.leafLaw).complex
      (fun bs => g (bs.2 ⟨0, L.hK⟩)) = (FiniteLaw.uniform (Fin ⌊N ^ 2⌋₊)).complex g := by
    intro g
    rw [FiniteLaw.prod_complex]
    exact (FiniteLaw.dirac_complex PUnit.unit _).trans
      (FiniteLaw.independentPi_reader_complex (fun _ => FiniteLaw.uniform (Fin ⌊N ^ 2⌋₊))
        (⟨0, L.hK⟩ : Fin L.K) g)
  have h1 : ∀ φ : ℤ → ℝ, (L.hist d₀ L.Xp).base.real (fun b => φ ((L.hist d₀ L.Xp).x b)) =
      cupRealMean ⌊N ^ 2⌋₊ φ := by
    intro φ
    change (L.intLaw.prod L.leafLaw).real (fun b => φ (L.Xp b)) = _
    simp_rw [hyv]
    rw [hleafLaw (fun n => φ ((n.val : ℤ) + 1)), cupT_cupRealMean_eq _ hN2]
  have hfin : L.Zf d₀ = (2 : ℝ) ^ A * 2 ^ (2 ^ A) := by unfold CUpTLeaf.Zf; rw [hAT]
  have hconc := L.leaf_conclusion d₀ Dt s R σ (fun _ => 0) errL N Q C c R₀ αC L.Xp 0 hf hgrid
    (fun f' hg hu => {
      hT := hT
      hs := hs
      htw := htw
      hP := fun i j => (hP i j).1
      hgrid := hg
      hunit := hu
      hR := hR
      hr := fun _ => hR₀
      hBl := fun _ => hB
      hRL := fun _ b => hRL b
      hmargin := fun e => by rw [hna e]; exact hmargin
      hshift := fun e => by rw [hna e]; change R₀ * A * ⌊N⌋₊ ≤ ⌊N ^ 2⌋₊; exact hshift
      hδ := fun _ => le_rfl
      hδR := fun _ b => by simp only [mul_zero, zero_mul]; positivity
      hσ := fun _ b => by
        change 1 / (R b : ℝ) ≤ 1 / (R b : ℝ) + 2 * (Q ^ 24)⁻¹ * R b
        have : 0 ≤ 2 * (Q ^ 24)⁻¹ * (R b : ℝ) := by
          have : 0 < Q := by linarith
          positivity
        linarith
      hσ1 := fun _ b => cupTSimpleSigma_le_one hQ (hR b) (hRQ b)
      hlin := by
        intro e b _ j ι0 _ u _ _ t _ _ i h2 hs' m
        rcases hsd with h | h
        · omega
        · subst h; exact m.elim0
      hret := by
        intro e b _ j ι0 _ z p p' hp hp' yv _ t _ _ m
        rcases hsd with h | h
        · subst h
          have hp0 : 0 < (lw b).weight p := lt_of_le_of_ne ((lw b).nonneg p) (Ne.symm hp)
          have hp0' : 0 < (lw b).weight p' := lt_of_le_of_ne ((lw b).nonneg p') (Ne.symm hp')
          have hb := hlw rfl b p p' hp0 hp0' m
          rw [cupT_hasse_one_eval (hP _ _).1, (hP _ _).2]
          have hRb : (4 : ℝ) ≤ R b := by exact_mod_cast hR b
          have hσR : 2 * (Q ^ 24)⁻¹ ≤ cupTSimpleSigma Q (R b) / R b := by
            unfold cupTSimpleSigma
            rw [le_div_iff₀ (by linarith)]
            have : 0 ≤ 1 / (R b : ℝ) := by positivity
            nlinarith
          calc circleNorm (((L.r e : ℝ) * ((p.val : ℝ) - p'.val)) * ((L.S ι0 e : ℝ) *
                Cl (Dt.grp b) * Dt.v b m))
              = circleNorm (((p.val : ℝ) - p'.val) * ((R₀ : ℝ) * (Cl (Dt.grp b) * Dt.v b m))) := by
                congr 1
                change ((R₀ : ℝ) * ((p.val : ℝ) - p'.val)) * (((1 : ℤ) : ℝ) * Cl (Dt.grp b) *
                  Dt.v b m) = _
                push_cast; ring
            _ ≤ 2 * (Q ^ 24)⁻¹ := hb
            _ ≤ _ := hσR
        · subst h; exact m.elim0
      herr := fun e => by
        rw [hna e, hoff e]
        exact le_rfl })
    h1
    (by
      intro E
      have := h1 (E.indicator 1)
      change |(L.intLaw.prod L.leafLaw).real (fun b => E.indicator 1 (L.Xp b)) - _| ≤ _
      change (L.intLaw.prod L.leafLaw).real (fun b => E.indicator 1 (L.Xp b)) = _ at this
      rw [this, sub_self, abs_zero]
      have : 0 < Q := by linarith
      positivity)
    (by
      intro b _
      refine ⟨Int.ModEq.refl _, fun k => ?_⟩
      change (R₀ : ℤ) ∣ 1 * R₀
      simp)
    (by
      intro ι0 _ u hu
      have hu0 := hu ⟨0, L.hK⟩
      change 1 - ((R₀ * A * ⌊N⌋₊ : ℕ) : ℤ) ≤ u ⟨0, L.hK⟩ ∧
        u ⟨0, L.hK⟩ ≤ ⌊N ^ 2⌋₊ + ((R₀ * A * ⌊N⌋₊ : ℕ) : ℤ) at hu0
      have hsum : (L.Xint ι0 + ∑ e, L.S ι0 e * u e : ℤ) = u ⟨0, L.hK⟩ := by
        rw [hsum1]
        change (0 : ℤ) + 1 * u ⟨0, L.hK⟩ = _
        ring
      rw [hsum]
      have hsh : ((R₀ * A * ⌊N⌋₊ : ℕ) : ℤ) ≤ ⌊N ^ 2⌋₊ := by exact_mod_cast hshift
      have hfl : ((⌊N ^ 2⌋₊ : ℕ) : ℝ) ≤ N ^ 2 := Nat.floor_le (sq_nonneg N)
      have h2 : |u ⟨0, L.hK⟩| ≤ 2 * (⌊N ^ 2⌋₊ : ℤ) := by
        rw [abs_le]; constructor <;> omega
      have h3 : (|u ⟨0, L.hK⟩| : ℝ) ≤ 2 * ((⌊N ^ 2⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
      linarith)
    (by
      intro _ b _
      refine ⟨rfl, fun k => ?_⟩
      change 1 * (R₀ : ℤ) = R₀
      ring)
    (by
      intro e ι0 _
      exact ⟨fun b j z => hchar b, hchar b0⟩)
    (by
      intro J _
      have : (L.intLaw.prod L.leafLaw).complex (fun b => J (L.Xp b)) = cupMean ⌊N ^ 2⌋₊ J := by
        simp_rw [hyv]
        rw [hleafLawC (fun n => J ((n.val : ℤ) + 1)), cupT_cupMean_eq _ hN2]
      rw [this, sub_self, norm_zero])
    le_rfl
    (by
      rw [hfin, hAT]
      simp only [mul_zero, zero_add]
      change ((1 : ℕ) : ℝ) * ((2 : ℝ) ^ A * 2 ^ (2 ^ A) * errL) ≤ _
      rw [Nat.cast_one, one_mul]
      exact herr)
  rw [hAT] at hconc
  exact hconc

end GelfondSarnak.PisotNumeration
