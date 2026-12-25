import GelfondSarnak.PisotNumeration.CQLowDatum
import GelfondSarnak.PisotNumeration.CQLowCube
import GelfondSarnak.PisotNumeration.CLowFFinal

/-!
# Paired lower elimination: the paired lower elimination

Paper, proof of Proposition `c:quadratic-local`: c:pisot-lower-elimination in the paired form
(`CQLocLowerElimStatement`, `c = 1`) for a quadratic unit of norm `−1`, from Barge's weak
finiteness:

1. for every datum of positive mass, differencing once per slot with the paired slot laws,
   cancellation of the slot factors and Haar replacement of the retained pair
   (`CQuadData.cqlow_datum`);
2. Hölder over the data (`clow_shell`);
3. c:quadratic-cube for the integrated cube integrals (`cqlow_cube_bound`), with constants
   uniform over the bounded number of slots and both signs (`CQuadData.cqlow_uniform_cube`),
   `‖aθ‖ = ‖Dθ‖` (`CQuadData.cqlow_resonanceD`);
4. the power errors and the `2^a`-th root exactly as in case (P) (`clowF_root`);
5. the bounded case from the unit case (`cqlow_lowerElim_of_unit`).

* `CQuadData.cqlow_lowerElim_unit`, `CQuadData.cqloc_lowerElim`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory ProbabilityTheory Finset

namespace CQuadData

variable (q : CQuadData)

set_option maxHeartbeats 4000000 in
/-- Paper, c:pisot-lower-elimination in the paired form of c:quadratic-local, for paired
discarded and central factors of modulus one, from Barge's weak finiteness (through
c:quadratic-cube, `cqnk_statementZs`, and the marker of `c:window-reading`). -/
theorem cqlow_lowerElim_unit (hW : WeakFiniteness) (h : q.σ = -1) :
    CQLowLowerElimUnitStatement q.β := by
  classical
  have hP := q.isPisot
  have hβ : 1 < q.β := hP.2.1
  have hd : 2 ≤ dimP q.β := by rw [q.dimP_eq_two]
  have h1pos : (0 : ℝ) < ((1 : Fld q.β) : ℝ) := by simp
  have hD₁ : IsIntegral ℤ (((0 : ℕ) : Fld q.β) * 1) := by
    rw [Nat.cast_zero, zero_mul]; exact isIntegral_zero
  obtain ⟨mk⟩ := clow_marker hW hP
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hZs := cqnk_statementZs q hW h
  have hF2pos : (0 : ℝ) < csampF2 q.β := by rw [hF2, hF1, hB1]; nlinarith
  refine ⟨min (5 / csampF2 q.β) (1 / ((csampA1 q.β : ℝ) + 2)), lt_min (by positivity) (by positivity),
    ?_⟩
  intro ε hε hεlt ng hng g₀ Cp _ _ grp κ₀ hκ₀ massBound Cdom C₁ CF
  have hεF : ε * csampF2 q.β ≤ 5 := by
    have := (lt_min_iff.1 hεlt).1
    rw [lt_div_iff₀ hF2pos] at this; linarith
  have hεA : ε * ((csampA1 q.β : ℝ) + 1) < 1 := by
    have h := (lt_min_iff.1 hεlt).2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨κD, CD, hκD, hCD, WD, hdatum⟩ := q.cqlow_datum hW h mk
  obtain ⟨c₀, hc₀, κo, Co, hκo, hCo, Wo, hord⟩ := clowF_slot_ord hP hd mk (1 : Fld q.β) h1pos
  obtain ⟨κc, Cc, hκc, hCc, Wc, hcent⟩ := clowF_slot_cent hP hd mk (1 : Fld q.β) h1pos 0 hD₁
    (Fin.elim0 : Fin 0 → ℕ)
  obtain ⟨r, hr, e, he0⟩ := clowF_enum grp g₀ κ₀ hκ₀
  obtain ⟨Jmax, hJmax⟩ : ∃ J : ℕ, 2 * (⌈2 / ε⌉₊ + 1) = J := ⟨_, rfl⟩
  obtain ⟨cU, CU, hcU, hCU, hcube⟩ := q.cqlow_uniform_cube hZs r Jmax hη hη1
    (max (max Cdom massBound) 0) C₁ (max CF 1) massBound
  obtain ⟨N₀, hN₀⟩ := clowF_scale hP hε hεF hεA (max WD (max Wo Wc))
  set Kshape : ℝ := (Jmax : ℝ) * 2 ^ Jmax * Fintype.card Cp + r * 2 ^ Jmax + 1 with hKshape
  set MB' : ℝ := max massBound 0 with hMB'
  set C' : ℝ := CU + MB' * (CD * Kshape + 12 * 2 ^ Jmax) with hC'
  set c' : ℝ := min cU (min κD 1) with hc'
  have hc'0 : 0 < c' := lt_min hcU (lt_min hκD one_pos)
  refine ⟨max 1 massBound * max 1 C', c' / 2 ^ Jmax, N₀, by positivity, ?_⟩
  intro N hN Ω _ mass vel arg hyp F hF
  obtain ⟨hN1, hW₀, hN5, hB0, hRM, hH, hQ8⟩ := hN₀ N hN
  have hWD : WD ≤ csampW q.β ε N := le_trans (le_max_left _ _) hW₀
  have hWo : Wo ≤ csampW q.β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW₀
  have hWc : Wc ≤ csampW q.β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW₀
  obtain ⟨ha1, haH⟩ := clowF_card_slots (β := q.β) g₀ ε N
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card (CLowSlot q.β g₀ ε N) = a := ⟨_, rfl⟩
  have hng2 : ng ≤ 2 := by rcases hng with h | h <;> omega
  have haJ : a ≤ Jmax := by
    rw [← hJmax, ← ha]
    calc Fintype.card (CLowSlot q.β g₀ ε N) ≤ ng * (csampH q.β ε N + 1) := haH
      _ ≤ 2 * (⌈2 / ε⌉₊ + 1) := Nat.mul_le_mul hng2 (by omega)
  have ha2 : (Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) + 2 ≤ csampQ q.β ε N := by
    have h1 : (a : ℝ) ≤ 2 * ((⌈2 / ε⌉₊ : ℝ) + 1) := by
      have : a ≤ 2 * (⌈2 / ε⌉₊ + 1) := hJmax ▸ haJ
      exact_mod_cast this
    have h2 : (⌈2 / ε⌉₊ : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 4 / ε = 2 * (2 / ε) := by ring
    rw [ha]
    linarith
  have haM := clowF_aM_le hP hd ha2
  obtain ⟨Q, hQ⟩ : ∃ Q, csampQ q.β ε N = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  have hm := hyp.mass_nonneg
  -- the datum bounds
  set Err : ℝ := CD * ((Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) *
      2 ^ Fintype.card (CLowSlot q.β g₀ ε N) * Fintype.card Cp +
      r * 2 ^ Fintype.card (CLowSlot q.β g₀ ε N) + 1) * Q ^ (-κD) +
      vdError (Fintype.card (CLowSlot q.β g₀ ε N)) (clowFm q.β (csampW q.β ε N) + 1)
        (csampT q.β ε N) with hErr
  set E : Ω → ℝ := fun ω => (FiniteLaw.independent (fun j =>
      (clowFSlotLaw (1 : Fld q.β) (vel ω) ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j)).prod
        (clowFSlotLaw (1 : Fld q.β) (vel ω) ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j)))).real
      (fun v => ‖∫ x, ccubeProd (cqnPair q (csampW q.β ε N) ((-1) ^ csampK q.β ε N)
          (ccubeZs (csampW q.β ε N))) (fun j => (F (e j).1).θ)
        (fun j => ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N)
          (arg ω (e j).1 0 - arg ω κ₀ 0)))
        (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
          csampWv q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) (vel ω g₀))) x‖) with hE
  set Y : Ω → ℝ := fun ω => ‖cupMean (csampT q.β ε N) (fun t =>
      ∏ κ, cqlocLowerValue q.β g₀ ε N (grp κ) (F κ) (arg ω κ t))‖ with hY
  have hYX : ∀ ω, 0 < mass ω → Y ω ^ (2 ^ Fintype.card (CLowSlot q.β g₀ ε N)) ≤ E ω + Err := by
    intro ω hω
    have h := hdatum ε N hWD hN1 hN5 hB0 hRM g₀ grp F hF (vel ω) (arg ω) (hyp.slope ω hω)
      (hyp.affine ω hω) haM r e κ₀
    rw [hQ, add_assoc] at h
    exact h
  -- the cube bound
  have hcubeB : ∑ ω, mass ω * E ω ≤
      CU * Q ^ (-(cU * distZ ((resonanceD q.β : ℝ) * (F κ₀).θ) ^ 2)) := by
    have h0 : ∀ ω, (fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) ω ⟨0, hr⟩ = 0 := fun ω => by
      simp only [he0, sub_self]
    have hoff : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → ∃ ν : Measure (UnitAddTorus (Fin (dimP q.β))),
        CLocFourierGood CF ε N ν ∧ ∀ S : Set (UnitAddTorus (Fin (dimP q.β))), MeasurableSet S →
          ∑ ω, mass ω * S.indicator 1 (ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampRstar q.β ε N)
            ((fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) ω j))) ≤
            Cdom * (ν S).toReal + C₁ * (csampQ q.β ε N) ^ (-1 : ℝ) := by
      intro j hj
      have hne : (e j).1 ≠ κ₀ := fun h =>
        hj (e.injective (Subtype.ext (by rw [he0]; exact h)))
      exact hyp.offset (e j).1 (e j).2 hne
    have htgt : ∀ ω, 0 < mass ω → ∀ (j : Fin (Fintype.card (CLowSlot q.β g₀ ε N)))
        (ℓ : Fin (dimP q.β) → ℤ), ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ q.β ε N ^ csampEtaStar q.β →
        ‖(clowFSlotLaw (1 : Fld q.β) (vel ω) ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j)).complex
          (fun s => ePhase ((drawStep s : ℝ) *
          csampRowW q.β 1 (csampM0 q.β ε N) (csampRstar q.β ε N) ℓ (vel ω g₀)))‖ ≤
          csampQ q.β ε N ^ (-3 : ℝ) := by
      intro ω hω j ℓ hℓ hℓn
      have hT := hyp.slope ω hω
      exact clowF_slot_target (1 : Fld q.β) (vel ω)
        (fun i r' => (hord ε N hWo hN1 hN5 g₀ (vel ω) hT i r').2.2)
        (fun i => (hcent ε N hWc hN1 hN5 hB0 g₀ (vel ω) hT i).2.2) _ ℓ hℓ hℓn
    have hcb := cqlow_cube_bound hP hd (1 : Fld q.β)
      (cqnPair q (csampW q.β ε N) ((-1) ^ csampK q.β ε N) (ccubeZs (csampW q.β ε N)))
      (q.a : ℝ) hRM hr hCU
      (hcube (Fintype.card (CLowSlot q.β g₀ ε N)) ha1 (ha ▸ haJ) (csampW q.β ε N)
        ((-1) ^ csampK q.β ε N) (neg_one_pow_eq_or ℤ _)) mass
      hm hyp.mass_le (fun j => (F (e j).1).θ) (fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) h0
      hoff (fun ω j =>
        clowFSlotLaw (1 : Fld q.β) (vel ω) ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j))
      (fun ω => vel ω g₀) htgt
    rw [hQ, ← q.cqlow_resonanceD h] at hcb
    simp only [he0] at hcb
    exact hcb
  -- Hölder over the data
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => norm_nonneg _
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω => FiniteLaw.real_nonneg _ fun _ => norm_nonneg _
  have hErr0 : 0 ≤ Err := add_nonneg (by positivity) (vdError_nonneg _ _ _)
  set X : Ω → ℝ := fun ω => if 0 < mass ω then E ω + Err else
      Y ω ^ (2 ^ Fintype.card (CLowSlot q.β g₀ ε N)) with hX
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by
    simp only [hX]; split_ifs
    · exact add_nonneg (hE0 ω) hErr0
    · exact pow_nonneg (hY0 ω) _
  have hYX' : ∀ ω, Y ω ^ (2 ^ Fintype.card (CLowSlot q.β g₀ ε N)) ≤ X ω := fun ω => by
    simp only [hX]; split_ifs with h
    · exact hYX ω h
    · exact le_rfl
  have hshell := clow_shell mass hm Y X hY0 (Fintype.card (CLowSlot q.β g₀ ε N)) hYX'
  have hSX : ∑ ω, mass ω * X ω ≤ ∑ ω, mass ω * E ω + (∑ ω, mass ω) * Err := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    simp only [hX]
    split_ifs with h
    · rw [mul_add]
    · have : mass ω = 0 := le_antisymm (not_lt.1 h) (hm ω)
      rw [this]; simp
  -- the errors
  set d2 := distZ ((resonanceD q.β : ℝ) * (F κ₀).θ) ^ 2 with hd2def
  have hd20 : 0 ≤ d2 := sq_nonneg _
  have hd21 : d2 ≤ 1 := ccube_distZ_sq_le _
  have hc'd : c' * d2 ≤ c' := mul_le_of_le_one_right hc'0.le hd21
  have hQc' : ∀ t : ℝ, c' ≤ t → Q ^ (-t) ≤ Q ^ (-(c' * d2)) := fun t ht =>
    clowF_rpow_mono hQ1 (by linarith)
  have hQd : 0 ≤ Q ^ (-(c' * d2)) := Real.rpow_nonneg hQ0.le _
  have h2a : (2 : ℝ) ^ Fintype.card (CLowSlot q.β g₀ ε N) ≤ 2 ^ Jmax :=
    pow_le_pow_right₀ (by norm_num) (ha ▸ haJ)
  have haJr : (Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) ≤ Jmax := by
    have := ha ▸ haJ; exact_mod_cast this
  have hErrB : Err ≤ (CD * Kshape + 12 * 2 ^ Jmax) * Q ^ (-(c' * d2)) := by
    have h1 : (Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CLowSlot q.β g₀ ε N) *
        Fintype.card Cp + r * 2 ^ Fintype.card (CLowSlot q.β g₀ ε N) + 1 ≤ Kshape := by
      rw [hKshape]
      have hCp : (0 : ℝ) ≤ Fintype.card Cp := Nat.cast_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h2 : (Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CLowSlot q.β g₀ ε N) ≤
          Jmax * 2 ^ Jmax := mul_le_mul haJr h2a (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right h2 hCp, mul_le_mul_of_nonneg_left h2a hr0]
    have h2 := clowF_vdError_le hP hd ε N (Fintype.card (CLowSlot q.β g₀ ε N))
    rw [hQ] at h2
    have h3 : Q ^ (-κD) ≤ Q ^ (-(c' * d2)) :=
      hQc' κD (le_trans (min_le_right _ _) (min_le_left _ _))
    have h4 : Q ^ (-1 : ℝ) ≤ Q ^ (-(c' * d2)) :=
      hQc' 1 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hQκ : 0 ≤ Q ^ (-κD) := Real.rpow_nonneg hQ0.le _
    have hQ1' : 0 ≤ Q ^ (-1 : ℝ) := Real.rpow_nonneg hQ0.le _
    have hK0 : 0 ≤ Kshape := by positivity
    calc Err ≤ CD * Kshape * Q ^ (-κD) + 12 * 2 ^ Jmax * Q ^ (-1 : ℝ) := by
          rw [hErr]
          have h5 : 12 * (2 : ℝ) ^ Fintype.card (CLowSlot q.β g₀ ε N) * Q ^ (-1 : ℝ) ≤
              12 * 2 ^ Jmax * Q ^ (-1 : ℝ) := by gcongr
          have h6 : CD * ((Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) *
              2 ^ Fintype.card (CLowSlot q.β g₀ ε N) * Fintype.card Cp +
              r * 2 ^ Fintype.card (CLowSlot q.β g₀ ε N) + 1) * Q ^ (-κD) ≤
              CD * Kshape * Q ^ (-κD) := by gcongr
          linarith
      _ ≤ CD * Kshape * Q ^ (-(c' * d2)) + 12 * 2 ^ Jmax * Q ^ (-(c' * d2)) := by gcongr
      _ = (CD * Kshape + 12 * 2 ^ Jmax) * Q ^ (-(c' * d2)) := by ring
  have hSXB : ∑ ω, mass ω * X ω ≤ C' * Q ^ (-(c' * d2)) := by
    have h1 : CU * Q ^ (-(cU * d2)) ≤ CU * Q ^ (-(c' * d2)) :=
      mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hd20))) hCU
    have hS0 : 0 ≤ ∑ ω, mass ω := Finset.sum_nonneg fun ω _ => hm ω
    have hSMB : ∑ ω, mass ω ≤ MB' := hyp.mass_le.trans (le_max_left _ _)
    have h2 : (∑ ω, mass ω) * Err ≤ MB' * ((CD * Kshape + 12 * 2 ^ Jmax) * Q ^ (-(c' * d2))) :=
      mul_le_mul hSMB hErrB hErr0 (le_max_right _ _)
    rw [hC']
    nlinarith [hSX, hcubeB]
  have hroot := clowF_root (p := 2 ^ Fintype.card (CLowSlot q.β g₀ ε N)) (P := 2 ^ Jmax)
    Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (ha ▸ haJ))
    (Finset.sum_nonneg fun ω _ => hm ω) hyp.mass_le
    (Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (hX0 ω)) hSXB hQ1
    (mul_nonneg hc'0.le hd20)
  unfold cqlocLowerMean
  rw [hQ]
  refine hshell.trans (le_of_le_of_eq hroot ?_)
  congr 2
  push_cast
  ring

/-- Paper: c:pisot-lower-elimination in the paired form used by c:quadratic-local, for a
quadratic unit of norm `−1`, from Barge's weak finiteness. -/
theorem cqloc_lowerElim (hW : WeakFiniteness) (h : q.σ = -1) : CQLocLowerElimStatement q.β :=
  cqlow_lowerElim_of_unit (q.cqlow_lowerElim_unit hW h)

end CQuadData

end GelfondSarnak.PisotNumeration
