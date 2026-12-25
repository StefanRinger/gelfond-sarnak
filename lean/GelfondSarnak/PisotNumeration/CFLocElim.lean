import GelfondSarnak.PisotNumeration.CFLocDatum
import GelfondSarnak.PisotNumeration.CLowFFinal

/-!
# Lemma c:pisot-lower-elimination, centred finite-state case (unit form)

Paper, c:pisot-lower-elimination, case (P), centred finite-state case, for discarded and
central factors of modulus one (`CFLocLowerElimUnitStatement`), from Barge's weak finiteness and
`c:matrix-cube` in canonical form (`CMatCubeStatementCan`):

1. for every datum of positive mass, differencing once per slot with the slot laws, cancellation
   of the slot factors and Haar replacement of the retained cube (`cfloc_datum`);
2. Hölder over the data (`clow_shell`);
3. c:matrix-cube for the integrated cube integrals (`cfloc_cube_bound`, the dummy offset
   carrying the factor `1`), with constants uniform over the bounded number
   `a ≤ 2(⌈2/ε⌉ + 1)` of slots (`cfloc_uniform_cube`);
4. all power errors `Q^{-κ}` are `≤ Q^{-c'}` and the `2^a`-th root is taken with the worst
   exponent `2^{J_max}` (`clowF_root`).

The proof is that of `clowF_lowerElim_unit` (scalar case) with c:matrix-cube in place of c:cube.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory
  Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The statement `CFLocLowerElimStatement` for discarded and central factors of modulus
one. -/
def CFLocLowerElimUnitStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
        (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
      ∀ (nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
      ∀ (massBound Cdom C₁ CF : ℝ),
        ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
          ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
          ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
            (arg : Ω → Cp → ℤ → ℝ),
            CLocLowerHyp c g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
            ∀ F : Cp → CFLocFactors nτ Q, (∀ κ, (F κ).Unit) →
            (∀ κ, grp κ = g₀ → CMatOptOK (β := β) Nm (F κ).ent) →
            ∀ E₀ : CMatEntry Q, (F κ₀).ent = some E₀ → E₀.centred = true →
              cflocLowerMean c Fr g₀ ε N τ D₁ L grp F mass arg ≤ C * csampQ β ε N ^ (-c₁)

/-- The entries of the enumerated copies with a dummy last offset carrying `1`. -/
theorem cfloc_snoc_ent {St : Type} {r : ℕ} (hr : 0 < r) (Er : Fin r → Option (CMatEntry St)) :
    clowFSnoc Er none ⟨0, by omega⟩ = Er ⟨0, hr⟩ :=
  (congrArg (clowFSnoc Er none) (Fin.ext rfl : (⟨0, by omega⟩ : Fin (r + 1)) =
    (⟨0, hr⟩ : Fin r).castSucc)).trans (clowFSnoc_castSucc Er none _)

theorem cfloc_snoc_ok {St : Type} [Fintype St] [DecidableEq St] {Nm : Automaton (⌊β⌋₊ + 1) St}
    {r : ℕ} {Er : Fin r → Option (CMatEntry St)} (h : ∀ j, CMatOptOK (β := β) Nm (Er j)) :
    ∀ j, CMatOptOK (β := β) Nm (clowFSnoc Er none j) := by
  intro j
  induction j using Fin.lastCases with
  | last => rw [clowFSnoc_last]; trivial
  | cast j => rw [clowFSnoc_castSucc]; exact h j

set_option maxHeartbeats 4000000 in
/-- Paper, c:pisot-lower-elimination (case (P), centred finite-state case) for discarded and
central factors of modulus one, from Barge's weak finiteness and c:matrix-cube. -/
theorem cfloc_lowerElim_unit (hW : WeakFiniteness) (hP : IsPisot β)
    (hint : ∀ n : ℤ, (n : ℝ) ≠ β) (hcan : CMatCubeStatementCan β) :
    CFLocLowerElimUnitStatement β := by
  classical
  have hβ : 1 < β := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP hint
  obtain ⟨mk⟩ := clow_marker hW hP
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hF2pos : (0 : ℝ) < csampF2 β := by rw [hF2, hF1, hB1]; nlinarith
  intro c hc St _ _ Nm Fr
  refine ⟨min (5 / csampF2 β) (1 / ((csampA1 β : ℝ) + 2)), lt_min (by positivity) (by positivity),
    ?_⟩
  intro ε hε hεlt ng hng g₀ Cp _ _ grp κ₀ hκ₀ nτ τ D₁ hD₁ hD₁c massBound Cdom C₁ CF
  have hεF : ε * csampF2 β ≤ 5 := by
    have := (lt_min_iff.1 hεlt).1
    rw [lt_div_iff₀ hF2pos] at this; linarith
  have hεA : ε * ((csampA1 β : ℝ) + 1) < 1 := by
    have h := (lt_min_iff.1 hεlt).2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨κD, CD, hκD, hCD, WD, hdatum⟩ := cfloc_datum hW hP hd mk c hc D₁ hD₁c τ
  obtain ⟨c₀, hc₀, κo, Co, hκo, hCo, Wo, hord⟩ := clowF_slot_ord hP hd mk c hc
  obtain ⟨κc, Cc, hκc, hCc, Wc, hcent⟩ := clowF_slot_cent hP hd mk c hc D₁ hD₁c τ
  obtain ⟨r, hr, e, he0⟩ := clowF_enum grp g₀ κ₀ hκ₀
  obtain ⟨Jmax, hJmax⟩ : ∃ J : ℕ, 2 * (⌈2 / ε⌉₊ + 1) = J := ⟨_, rfl⟩
  obtain ⟨cU, CU, hcU, hCU, hcube⟩ := cfloc_uniform_cube hP hcan St Nm Fr r Jmax hη hη1
    (max (max Cdom massBound) 0) C₁ (max CF 1) massBound
  obtain ⟨N₀, hN₀⟩ := clowF_scale hP hε hεF hεA (max WD (max Wo Wc))
  set Kshape : ℝ := (Jmax : ℝ) * 2 ^ Jmax * Fintype.card Cp + r * 2 ^ Jmax + 1 with hKshape
  set MB' : ℝ := max massBound 0 with hMB'
  set C' : ℝ := CU + MB' * (CD * Kshape + 12 * 2 ^ Jmax) with hC'
  set c' : ℝ := min cU (min κD 1) with hc'
  have hc'0 : 0 < c' := lt_min hcU (lt_min hκD one_pos)
  refine ⟨max 1 massBound * max 1 C', c' / 2 ^ Jmax, N₀, by positivity, ?_⟩
  intro N hN L hL Ω _ mass vel arg hyp F hF hok E₀ hE₀ hcen
  obtain ⟨hN1, hW₀, hN5, hB0, hRM, hH, hQ8⟩ := hN₀ N hN
  have hWD : WD ≤ csampW β ε N := le_trans (le_max_left _ _) hW₀
  have hWo : Wo ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW₀
  have hWc : Wc ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW₀
  obtain ⟨ha1, haH⟩ := clowF_card_slots (β := β) g₀ ε N
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card (CLowSlot β g₀ ε N) = a := ⟨_, rfl⟩
  have hng2 : ng ≤ 2 := by rcases hng with h | h <;> omega
  have haJ : a ≤ Jmax := by
    rw [← hJmax, ← ha]
    calc Fintype.card (CLowSlot β g₀ ε N) ≤ ng * (csampH β ε N + 1) := haH
      _ ≤ 2 * (⌈2 / ε⌉₊ + 1) := Nat.mul_le_mul hng2 (by omega)
  have ha2 : (Fintype.card (CLowSlot β g₀ ε N) : ℝ) + 2 ≤ csampQ β ε N := by
    have h1 : (a : ℝ) ≤ 2 * ((⌈2 / ε⌉₊ : ℝ) + 1) := by
      have : a ≤ 2 * (⌈2 / ε⌉₊ + 1) := hJmax ▸ haJ
      exact_mod_cast this
    have h2 : (⌈2 / ε⌉₊ : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 4 / ε = 2 * (2 / ε) := by ring
    rw [ha]
    linarith
  have haM := clowF_aM_le hP hd ha2
  obtain ⟨Q, hQ⟩ : ∃ Q, csampQ β ε N = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  have hm := hyp.mass_nonneg
  -- the datum bounds
  set Er : Fin r → Option (CMatEntry St) := fun j => (F (e j).1).ent with hEr
  set Err : ℝ := CD * ((Fintype.card (CLowSlot β g₀ ε N) : ℝ) *
      2 ^ Fintype.card (CLowSlot β g₀ ε N) * Fintype.card Cp +
      r * 2 ^ Fintype.card (CLowSlot β g₀ ε N) + 1) * Q ^ (-κD) +
      vdError (Fintype.card (CLowSlot β g₀ ε N)) (clowFm β (csampW β ε N) + 1)
        (csampT β ε N) with hErr
  set E : Ω → ℝ := fun ω => (FiniteLaw.independent (fun j =>
      (clowFSlotLaw c (vel ω) ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j)).prod
        (clowFSlotLaw c (vel ω) ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j)))).real
      (fun v => ‖∫ x, cmatProd Fr Er (cmatCan (csampW β ε N))
        (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (arg ω (e j).1 0 - arg ω κ₀ 0)))
        (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
          csampWv β c (csampM0 β ε N) (csampR β ε N) (vel ω g₀))) x‖) with hE
  set Y : Ω → ℝ := fun ω => ‖cupMean (csampT β ε N) (fun t =>
      ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (F κ) (arg ω κ t))‖ with hY
  have hYX : ∀ ω, 0 < mass ω → Y ω ^ (2 ^ Fintype.card (CLowSlot β g₀ ε N)) ≤ E ω + Err := by
    intro ω hω
    have h := hdatum ε N hWD hN1 hN5 hB0 hRM Fr g₀ grp F hF (vel ω) (arg ω) (hyp.slope ω hω)
      (hyp.affine ω hω) L hL haM r e κ₀
    rw [hQ, add_assoc] at h
    exact h
  -- the cube bound
  have hcubeB : ∑ ω, mass ω * E ω ≤ CU * Q ^ (-cU) := by
    have h0 : ∀ ω, (fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) ω ⟨0, hr⟩ = 0 := fun ω => by
      simp only [he0, sub_self]
    have hoff : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → ∃ ν : Measure (UnitAddTorus (Fin (dimP β))),
        CLocFourierGood CF ε N ν ∧ ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
          ∑ ω, mass ω * S.indicator 1 (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N)
            ((fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) ω j))) ≤
            Cdom * (ν S).toReal + C₁ * (csampQ β ε N) ^ (-1 : ℝ) := by
      intro j hj
      have hne : (e j).1 ≠ κ₀ := fun h =>
        hj (e.injective (Subtype.ext (by rw [he0]; exact h)))
      exact hyp.offset (e j).1 (e j).2 hne
    have htgt : ∀ ω, 0 < mass ω → ∀ (j : Fin (Fintype.card (CLowSlot β g₀ ε N)))
        (ℓ : Fin (dimP β) → ℤ), ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFSlotLaw c (vel ω) ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j)).complex
          (fun s => ePhase ((drawStep s : ℝ) *
          csampRowW β c (csampM0 β ε N) (csampRstar β ε N) ℓ (vel ω g₀)))‖ ≤
          csampQ β ε N ^ (-3 : ℝ) := by
      intro ω hω j ℓ hℓ hℓn
      have hT := hyp.slope ω hω
      exact clowF_slot_target c (vel ω)
        (fun i r' => (hord ε N hWo hN1 hN5 g₀ (vel ω) hT i r').2.2)
        (fun i => (hcent ε N hWc hN1 hN5 hB0 g₀ (vel ω) hT i).2.2) _ ℓ hℓ hℓn
    have hE0' : clowFSnoc Er none ⟨0, by omega⟩ = some E₀ := by
      rw [cfloc_snoc_ent hr Er]
      simp only [hEr, he0]
      exact hE₀
    have hok' := cfloc_snoc_ok (Er := Er) fun j => hok (e j).1 (e j).2
    have h := cfloc_cube_bound hP hd c hRM hr (Cdom := Cdom) (CF := CF) (C₁ := C₁)
      (Bd := CU * csampQ β ε N ^ (-cU))
      (mul_nonneg hCU (Real.rpow_nonneg (clowF_Q_pos hβ _).le _))
      (cmatProd Fr Er (cmatCan (csampW β ε N)))
      (cmatProd Fr (clowFSnoc Er none) (cmatCan (csampW β ε N)))
      (cfloc_snoc_none Fr Er (csampW β ε N))
      (fun μ ν h1 h2 => hcube (Fintype.card (CLowSlot β g₀ ε N)) ha1 (ha ▸ haJ) (csampW β ε N)
        (clowFSnoc Er none) E₀ μ ν hE0' hcen hok' h1 h2)
      mass hm hyp.mass_le (fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) h0
      hoff (fun ω j => clowFSlotLaw c (vel ω) ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j))
      (fun ω => vel ω g₀) htgt
    rw [hQ] at h
    exact h
  -- Hölder over the data
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => norm_nonneg _
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω => FiniteLaw.real_nonneg _ fun _ => norm_nonneg _
  have hErr0 : 0 ≤ Err := add_nonneg (by positivity) (vdError_nonneg _ _ _)
  set X : Ω → ℝ := fun ω => if 0 < mass ω then E ω + Err else
      Y ω ^ (2 ^ Fintype.card (CLowSlot β g₀ ε N)) with hX
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by
    simp only [hX]; split_ifs
    · exact add_nonneg (hE0 ω) hErr0
    · exact pow_nonneg (hY0 ω) _
  have hYX' : ∀ ω, Y ω ^ (2 ^ Fintype.card (CLowSlot β g₀ ε N)) ≤ X ω := fun ω => by
    simp only [hX]; split_ifs with h
    · exact hYX ω h
    · exact le_rfl
  have hshell := clow_shell mass hm Y X hY0 (Fintype.card (CLowSlot β g₀ ε N)) hYX'
  have hSX : ∑ ω, mass ω * X ω ≤ ∑ ω, mass ω * E ω + (∑ ω, mass ω) * Err := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    simp only [hX]
    split_ifs with h
    · rw [mul_add]
    · have : mass ω = 0 := le_antisymm (not_lt.1 h) (hm ω)
      rw [this]; simp
  -- the errors
  have hQc' : ∀ t : ℝ, c' ≤ t → Q ^ (-t) ≤ Q ^ (-c') := fun t ht =>
    clowF_rpow_mono hQ1 (by linarith)
  have hQd : 0 ≤ Q ^ (-c') := Real.rpow_nonneg hQ0.le _
  have h2a : (2 : ℝ) ^ Fintype.card (CLowSlot β g₀ ε N) ≤ 2 ^ Jmax :=
    pow_le_pow_right₀ (by norm_num) (ha ▸ haJ)
  have haJr : (Fintype.card (CLowSlot β g₀ ε N) : ℝ) ≤ Jmax := by
    have := ha ▸ haJ; exact_mod_cast this
  have hErrB : Err ≤ (CD * Kshape + 12 * 2 ^ Jmax) * Q ^ (-c') := by
    have h1 : (Fintype.card (CLowSlot β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CLowSlot β g₀ ε N) *
        Fintype.card Cp + r * 2 ^ Fintype.card (CLowSlot β g₀ ε N) + 1 ≤ Kshape := by
      rw [hKshape]
      have hCp : (0 : ℝ) ≤ Fintype.card Cp := Nat.cast_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h2 : (Fintype.card (CLowSlot β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CLowSlot β g₀ ε N) ≤
          Jmax * 2 ^ Jmax := mul_le_mul haJr h2a (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right h2 hCp, mul_le_mul_of_nonneg_left h2a hr0]
    have h2 := clowF_vdError_le hP hd ε N (Fintype.card (CLowSlot β g₀ ε N))
    rw [hQ] at h2
    have h3 : Q ^ (-κD) ≤ Q ^ (-c') :=
      hQc' κD (le_trans (min_le_right _ _) (min_le_left _ _))
    have h4 : Q ^ (-1 : ℝ) ≤ Q ^ (-c') :=
      hQc' 1 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hQκ : 0 ≤ Q ^ (-κD) := Real.rpow_nonneg hQ0.le _
    have hQ1' : 0 ≤ Q ^ (-1 : ℝ) := Real.rpow_nonneg hQ0.le _
    have hK0 : 0 ≤ Kshape := by positivity
    calc Err ≤ CD * Kshape * Q ^ (-κD) + 12 * 2 ^ Jmax * Q ^ (-1 : ℝ) := by
          rw [hErr]
          have h5 : 12 * (2 : ℝ) ^ Fintype.card (CLowSlot β g₀ ε N) * Q ^ (-1 : ℝ) ≤
              12 * 2 ^ Jmax * Q ^ (-1 : ℝ) := by gcongr
          have h6 : CD * ((Fintype.card (CLowSlot β g₀ ε N) : ℝ) *
              2 ^ Fintype.card (CLowSlot β g₀ ε N) * Fintype.card Cp +
              r * 2 ^ Fintype.card (CLowSlot β g₀ ε N) + 1) * Q ^ (-κD) ≤
              CD * Kshape * Q ^ (-κD) := by gcongr
          linarith
      _ ≤ CD * Kshape * Q ^ (-c') + 12 * 2 ^ Jmax * Q ^ (-c') := by gcongr
      _ = (CD * Kshape + 12 * 2 ^ Jmax) * Q ^ (-c') := by ring
  have hSXB : ∑ ω, mass ω * X ω ≤ C' * Q ^ (-c') := by
    have h1 : CU * Q ^ (-cU) ≤ CU * Q ^ (-c') :=
      mul_le_mul_of_nonneg_left (hQc' cU (min_le_left _ _)) hCU
    have hS0 : 0 ≤ ∑ ω, mass ω := Finset.sum_nonneg fun ω _ => hm ω
    have hSMB : ∑ ω, mass ω ≤ MB' := hyp.mass_le.trans (le_max_left _ _)
    have h2 : (∑ ω, mass ω) * Err ≤ MB' * ((CD * Kshape + 12 * 2 ^ Jmax) * Q ^ (-c')) :=
      mul_le_mul hSMB hErrB hErr0 (le_max_right _ _)
    rw [hC']
    nlinarith [hSX, hcubeB]
  have hroot := clowF_root (p := 2 ^ Fintype.card (CLowSlot β g₀ ε N)) (P := 2 ^ Jmax)
    Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (ha ▸ haJ))
    (Finset.sum_nonneg fun ω _ => hm ω) hyp.mass_le
    (Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (hX0 ω)) hSXB hQ1 hc'0.le
  unfold cflocLowerMean
  rw [hQ]
  refine hshell.trans (le_of_le_of_eq hroot ?_)
  congr 2
  push_cast
  ring

end GelfondSarnak.PisotNumeration
