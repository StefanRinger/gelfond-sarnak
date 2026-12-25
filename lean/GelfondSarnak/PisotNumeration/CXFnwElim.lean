import GelfondSarnak.PisotNumeration.CXFnwDatum
import GelfondSarnak.PisotNumeration.CXFnwSepOpp
import GelfondSarnak.PisotNumeration.CFLocElim

/-!
# The lower elimination with the negative retained window, unit-modulus case

Paper, proof of Lemma `c:negative-window`, "Lower elimination", for discarded and central
factors of modulus one: the datum bound (`cxfnw_datum`), the cube bound of `c:matrix-cube` under
the offset domination and the slot targets at `R_{*,-}` (`cxfnw_cube_bound`,
`cfloc_uniform_cube`), Hölder over the data and the root, as in the proof of
`cfloc_lowerElim_unit`; the number of slots is bounded as in case (B) (the negative windows
`r < H_- = O(1/(εν))`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The statement `CXFnwLowerElimStatement` for discarded and central factors of modulus one. -/
def CXFnwLowerElimUnitStatement : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
        (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
      ∀ (nτ : ℕ) (τ : Fin nτ → ℕ) (massBound Cdom C₁ CF : ℝ),
        ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
          ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
            (arg : Ω → Cp → ℤ → ℝ),
            CXFnwLowerHyp g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
            ∀ F : Cp → CXFnwFactors nτ Q, (∀ κ, (F κ).Unit) →
            (∀ κ, grp κ = g₀ → CMatOptOK (β := β) Nm (F κ).ent) →
            ∀ E₀ : CMatEntry Q, (F κ₀).ent = some E₀ → E₀.centred = true →
              cxfnwLowerMean Fr g₀ ε N τ grp F mass arg ≤ C * csampQ β ε N ^ (-c₁)

/-- The geometry of the negative retained window at the scale `(ε, N)`, `ε ≤ 1/10`, for large
`N`: `m_- ≥ 2` and the top level lies within the negative affine range. -/
theorem cxfnw_geom_scale (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      2 ≤ cxfnwM β ε N ∧ cxfnwTop β ε N ≤ cnegHm β ε N * csampW β ε N := by
  have hβ1 := hP.2.1
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  obtain ⟨N₀, hN₀⟩ := cxfnw_scale hP hd hε 1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hT1, hW1, hlQ, -, -, -, -⟩ := hN₀ N hN
  have hlQ0 : 0 < Real.log (csampQ β ε N) := by
    unfold csampQ
    rw [Real.log_pow]
    have : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW1
    nlinarith
  set x := Real.logb (csampQ β ε N) N with hx
  have hx10 : 10 ≤ x := by
    rw [hx, Real.logb, le_div_iff₀ hlQ0]
    nlinarith
  have hx0 : 0 ≤ x := by linarith
  have h5 : 1 < x / (5 * csampNu β) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hM2 : 2 ≤ cxfnwM β ε N := by
    have : 1 < cxfnwM β ε N := by
      unfold cxfnwM
      rw [← hx]
      exact Nat.lt_ceil.2 (by exact_mod_cast h5)
    omega
  refine ⟨hM2, ?_⟩
  have hMH : cxfnwM β ε N ≤ cnegHm β ε N := by
    unfold cxfnwM cnegHm
    rw [← hx]
    have : x / (5 * csampNu β) ≤ x / csampNu β :=
      div_le_div_of_nonneg_left hx0 hν (by linarith)
    have := Nat.ceil_mono this
    omega
  have hTK : cxfnwTop β ε N ≤ cxfnwK β ε N := Nat.sub_le _ _
  have hKH : cxfnwK β ε N ≤ cnegHm β ε N * csampW β ε N := by
    unfold cxfnwK
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ hMH
  omega

theorem cxfnw_card_slots {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) :
    1 ≤ Fintype.card (CXFnwSlot β g₀ ε N) ∧
      Fintype.card (CXFnwSlot β g₀ ε N) ≤ ng * (csampH β ε N + 1 + cnegHm β ε N) := by
  classical
  constructor
  · exact Fintype.card_pos_iff.2 ⟨⟨g₀, none⟩⟩
  · rw [Fintype.card_sigma]
    have h : ∀ i : Fin ng,
        Fintype.card (Option (cxfnwPosSet β ε N ⊕ cxfnwNegSet β g₀ ε N i)) ≤
        csampH β ε N + 1 + cnegHm β ε N := fun i => by
      rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : (cxfnwPosSet β ε N).card ≤ csampH β ε N := by
        unfold cxfnwPosSet; rw [Nat.card_Ioc]; omega
      have h2 : (cxfnwNegSet β g₀ ε N i).card ≤ cnegHm β ε N := by
        unfold cxfnwNegSet
        refine (Finset.card_filter_le _ _).trans ?_
        unfold cnegNegSet; rw [Nat.card_Ico]; omega
      omega
    calc ∑ i : Fin ng, Fintype.card (Option (cxfnwPosSet β ε N ⊕ cxfnwNegSet β g₀ ε N i))
        ≤ ∑ _i : Fin ng, (csampH β ε N + 1 + cnegHm β ε N) := Finset.sum_le_sum fun i _ => h i
      _ = ng * (csampH β ε N + 1 + cnegHm β ε N) := by rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]

set_option maxHeartbeats 4000000 in
/-- Paper, c:negative-window (lower elimination) for discarded and central factors of modulus
one, from Barge's weak finiteness and c:matrix-cube. -/
theorem cxfnw_lowerElim_unit (hW : WeakFiniteness) (hP : IsPisot β)
    (hint : ∀ n : ℤ, (n : ℝ) ≠ β) (hcan : CMatCubeStatementCan β) :
    CXFnwLowerElimUnitStatement β := by
  classical
  have hβ : 1 < β := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP hint
  obtain ⟨mk⟩ := clow_marker hW hP
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hF2pos : (0 : ℝ) < csampF2 β := by rw [hF2, hF1, hB1]; nlinarith
  have hν := csep_nu_pos hP hd
  intro St _ _ Nm Fr
  refine ⟨min (min (5 / csampF2 β) (1 / ((csampA1 β : ℝ) + 2))) (1 / 10),
    lt_min (lt_min (by positivity) (by positivity)) (by norm_num), ?_⟩
  intro ε hε hεlt ng hng g₀ Cp _ _ grp κ₀ hκ₀ nτ τ massBound Cdom C₁ CF
  have hεlt' := (lt_min_iff.1 hεlt).1
  have hε10 : ε ≤ 1 / 10 := (lt_min_iff.1 hεlt).2.le
  have hεF : ε * csampF2 β ≤ 5 := by
    have := (lt_min_iff.1 hεlt').1
    rw [lt_div_iff₀ hF2pos] at this; linarith
  have hεA : ε * ((csampA1 β : ℝ) + 1) < 1 := by
    have h := (lt_min_iff.1 hεlt').2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨κD, CD, hκD, hCD, WD, hdatum⟩ := cxfnw_datum hW hP hd mk τ
  obtain ⟨c₀, hc₀, κo, Co, hκo, hCo, Wo, hpos⟩ := cxfnwF_slot_pos hP hd mk
  obtain ⟨c₀', hc₀', κn, Cn, hκn, hCn, Wn, hneg⟩ := cxfnwF_slot_neg hP hd mk
  obtain ⟨κc, Cc, hκc, hCc, Wc, hcent⟩ := cxfnwF_slot_cent hP hd mk τ
  obtain ⟨r, hr, e, he0⟩ := clowF_enum grp g₀ κ₀ hκ₀
  obtain ⟨Jmax, hJmax⟩ : ∃ J : ℕ, 2 * (⌈2 / ε⌉₊ + 1 + (⌈(⌈2 / ε⌉₊ : ℝ) / csampNu β⌉₊ + 3)) = J :=
    ⟨_, rfl⟩
  obtain ⟨Wq, hWq⟩ := pow_unbounded_of_one_lt (4 / ε + 4 / ε / csampNu β + 2 / csampNu β + 20) hβ
  obtain ⟨cU, CU, hcU, hCU, hcube⟩ := cfloc_uniform_cube hP hcan St Nm Fr r Jmax hη hη1
    (max (max Cdom massBound) 0) C₁ (max CF 1) massBound
  obtain ⟨N₀a, hN₀a⟩ := clowF_scale hP hε hεF hεA (max WD (max (max Wo Wn) (max Wc Wq)))
  obtain ⟨N₀b, hN₀b⟩ := cxfnw_geom_scale hP hd hε hε10
  set Kshape : ℝ := (Jmax : ℝ) * 2 ^ Jmax * Fintype.card Cp + r * 2 ^ Jmax + 1 with hKshape
  set MB' : ℝ := max massBound 0 with hMB'
  set C' : ℝ := CU + MB' * (CD * Kshape + 12 * 2 ^ Jmax) with hC'
  set c' : ℝ := min cU (min κD 1) with hc'
  have hc'0 : 0 < c' := lt_min hcU (lt_min hκD one_pos)
  refine ⟨max 1 massBound * max 1 C', c' / 2 ^ Jmax, max N₀a N₀b, by positivity, ?_⟩
  intro N hN Ω _ mass vel arg hyp F hF hok E₀ hE₀ hcen
  obtain ⟨hN1, hW₀, hN5, hB0, -, hH, -⟩ := hN₀a N (le_trans (le_max_left _ _) hN)
  obtain ⟨hM2, hTopH⟩ := hN₀b N (le_trans (le_max_right _ _) hN)
  have hK2 : 2 * csampW β ε N ≤ cxfnwK β ε N := (cxfnw_geom hM2).2.2.2
  have hWD : WD ≤ csampW β ε N := le_trans (le_max_left _ _) hW₀
  have hW₀' : max (max Wo Wn) (max Wc Wq) ≤ csampW β ε N := le_trans (le_max_right _ _) hW₀
  have hWo : Wo ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW₀'
  have hWn : Wn ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW₀'
  have hWc : Wc ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW₀'
  have hWq' : Wq ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW₀'
  have hQq : 4 / ε + 4 / ε / csampNu β + 2 / csampNu β + 20 ≤ csampQ β ε N :=
    hWq.le.trans (pow_le_pow_right₀ hβ.le hWq')
  have hHm : cnegHm β ε N ≤ ⌈(⌈2 / ε⌉₊ : ℝ) / csampNu β⌉₊ + 3 := by
    unfold cnegHm
    have h0 : Real.logb (csampQ β ε N) N ≤ (⌈2 / ε⌉₊ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hH)
    have h1 : Real.logb (csampQ β ε N) N / csampNu β ≤ (⌈2 / ε⌉₊ : ℝ) / csampNu β :=
      div_le_div_of_nonneg_right h0 hν.le
    have := Nat.ceil_mono h1
    omega
  obtain ⟨ha1, haH⟩ := cxfnw_card_slots (β := β) g₀ ε N
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card (CXFnwSlot β g₀ ε N) = a := ⟨_, rfl⟩
  have hng2 : ng ≤ 2 := by rcases hng with h | h <;> omega
  have haJ : a ≤ Jmax := by
    rw [← hJmax, ← ha]
    calc Fintype.card (CXFnwSlot β g₀ ε N) ≤ ng * (csampH β ε N + 1 + cnegHm β ε N) := haH
      _ ≤ 2 * (⌈2 / ε⌉₊ + 1 + (⌈(⌈2 / ε⌉₊ : ℝ) / csampNu β⌉₊ + 3)) :=
          Nat.mul_le_mul hng2 (by omega)
  have ha2 : (Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) + 2 ≤ csampQ β ε N := by
    have h1 : (a : ℝ) ≤ 2 * ((⌈2 / ε⌉₊ : ℝ) + 1 + ((⌈(⌈2 / ε⌉₊ : ℝ) / csampNu β⌉₊ : ℝ) + 3)) := by
      have : a ≤ 2 * (⌈2 / ε⌉₊ + 1 + (⌈(⌈2 / ε⌉₊ : ℝ) / csampNu β⌉₊ + 3)) := hJmax ▸ haJ
      exact_mod_cast this
    have h2 : (⌈2 / ε⌉₊ : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (⌈(⌈2 / ε⌉₊ : ℝ) / csampNu β⌉₊ : ℝ) < (⌈2 / ε⌉₊ : ℝ) / csampNu β + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h4 : (⌈2 / ε⌉₊ : ℝ) / csampNu β ≤ (2 / ε + 1) / csampNu β :=
      div_le_div_of_nonneg_right h2.le hν.le
    have : (2 / ε + 1) / csampNu β = 2 / ε / csampNu β + 1 / csampNu β := by ring
    have : 4 / ε = 2 * (2 / ε) := by ring
    have : 4 / ε / csampNu β = 2 * (2 / ε / csampNu β) := by ring
    have : 2 / csampNu β = 2 * (1 / csampNu β) := by ring
    rw [ha]
    linarith
  have haM := clowF_aM_le hP hd ha2
  obtain ⟨Q, hQ⟩ : ∃ Q, csampQ β ε N = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  have hm := hyp.mass_nonneg
  -- the datum bounds
  set Er : Fin r → Option (CMatEntry St) := fun j => (F (e j).1).ent with hEr
  set Err : ℝ := CD * ((Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) *
      2 ^ Fintype.card (CXFnwSlot β g₀ ε N) * Fintype.card Cp +
      r * 2 ^ Fintype.card (CXFnwSlot β g₀ ε N) + 1) * Q ^ (-κD) +
      vdError (Fintype.card (CXFnwSlot β g₀ ε N)) (clowFm β (csampW β ε N) + 1)
        (csampT β ε N) with hErr
  set E : Ω → ℝ := fun ω => (FiniteLaw.independent (fun j =>
      (cxfnwSlotLaw (vel ω) ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j)).prod
        (cxfnwSlotLaw (vel ω) ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j)))).real
      (fun v => ‖∫ x, cmatProd Fr Er (cmatCan (csampW β ε N))
        (fun j => ctorProj (cnegPt β (cxfnwTop β ε N) (arg ω (e j).1 0 - arg ω κ₀ 0)))
        (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
          cnegWv β (csampM0 β ε N) (cxfnwTop β ε N) (vel ω g₀))) x‖) with hE
  set Y : Ω → ℝ := fun ω => ‖cupMean (csampT β ε N) (fun t =>
      ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg ω κ t))‖ with hY
  have hYX : ∀ ω, 0 < mass ω → Y ω ^ (2 ^ Fintype.card (CXFnwSlot β g₀ ε N)) ≤ E ω + Err := by
    intro ω hω
    have h := hdatum ε N hWD hN1 hN5 hB0 hM2 hTopH Fr g₀ grp F hF (vel ω) (arg ω)
      (hyp.slope ω hω) (hyp.affine ω hω) (hyp.naffine ω hω) haM r e κ₀
    rw [hQ, add_assoc] at h
    exact h
  -- the cube bound
  have hcubeB : ∑ ω, mass ω * E ω ≤ CU * Q ^ (-cU) := by
    have h0 : ∀ ω, (fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) ω ⟨0, hr⟩ = 0 := fun ω => by
      simp only [he0, sub_self]
    have hoff : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → ∃ ν : Measure (UnitAddTorus (Fin (dimP β))),
        CLocFourierGood CF ε N ν ∧ ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
          ∑ ω, mass ω * S.indicator 1 (ctorProj (cnegPt β (cxfnwStar β ε N)
            ((fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) ω j))) ≤
            Cdom * (ν S).toReal + C₁ * (csampQ β ε N) ^ (-1 : ℝ) := by
      intro j hj
      have hne : (e j).1 ≠ κ₀ := fun h =>
        hj (e.injective (Subtype.ext (by rw [he0]; exact h)))
      exact hyp.offset (e j).1 (e j).2 hne
    have htgt : ∀ ω, 0 < mass ω → ∀ (j : Fin (Fintype.card (CXFnwSlot β g₀ ε N)))
        (ℓ : Fin (dimP β) → ℤ), ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(cxfnwSlotLaw (vel ω) ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j)).complex
          (fun s => ePhase ((drawStep s : ℝ) *
          cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel ω g₀)))‖ ≤
          csampQ β ε N ^ (-3 : ℝ) := by
      intro ω hω j ℓ hℓ hℓn
      have hT := hyp.slope ω hω
      exact cxfnwF_slot_target (vel ω)
        (fun i r' => (hpos ε N hWo hN1 hN5 g₀ (vel ω) hT i r').2.2)
        (fun i r' => (hneg ε N hWn hN1 hN5 g₀ (vel ω) hT i r').2.2)
        (fun i => (hcent ε N hWc hN1 hN5 hB0 g₀ (vel ω) hT i).2.2) _ ℓ hℓ hℓn
    have hE0' : clowFSnoc Er none ⟨0, by omega⟩ = some E₀ := by
      rw [cfloc_snoc_ent hr Er]
      simp only [hEr, he0]
      exact hE₀
    have hok' := cfloc_snoc_ok (Er := Er) fun j => hok (e j).1 (e j).2
    have h := cxfnw_cube_bound hP hd hK2 hr (Cdom := Cdom) (CF := CF) (C₁ := C₁)
      (Bd := CU * csampQ β ε N ^ (-cU))
      (mul_nonneg hCU (Real.rpow_nonneg (clowF_Q_pos hβ _).le _))
      (cmatProd Fr Er (cmatCan (csampW β ε N)))
      (cmatProd Fr (clowFSnoc Er none) (cmatCan (csampW β ε N)))
      (cfloc_snoc_none Fr Er (csampW β ε N))
      (fun μ ν h1 h2 => hcube (Fintype.card (CXFnwSlot β g₀ ε N)) ha1 (ha ▸ haJ) (csampW β ε N)
        (clowFSnoc Er none) E₀ μ ν hE0' hcen hok' h1 h2)
      mass hm hyp.mass_le (fun ω j => arg ω (e j).1 0 - arg ω κ₀ 0) h0
      hoff (fun ω j => cxfnwSlotLaw (vel ω) ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j))
      (fun ω => vel ω g₀) htgt
    rw [hQ] at h
    exact h
  -- Hölder over the data
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => norm_nonneg _
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω => FiniteLaw.real_nonneg _ fun _ => norm_nonneg _
  have hErr0 : 0 ≤ Err := add_nonneg (by positivity) (vdError_nonneg _ _ _)
  set X : Ω → ℝ := fun ω => if 0 < mass ω then E ω + Err else
      Y ω ^ (2 ^ Fintype.card (CXFnwSlot β g₀ ε N)) with hX
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by
    simp only [hX]; split_ifs
    · exact add_nonneg (hE0 ω) hErr0
    · exact pow_nonneg (hY0 ω) _
  have hYX' : ∀ ω, Y ω ^ (2 ^ Fintype.card (CXFnwSlot β g₀ ε N)) ≤ X ω := fun ω => by
    simp only [hX]; split_ifs with h
    · exact hYX ω h
    · exact le_rfl
  have hshell := clow_shell mass hm Y X hY0 (Fintype.card (CXFnwSlot β g₀ ε N)) hYX'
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
  have h2a : (2 : ℝ) ^ Fintype.card (CXFnwSlot β g₀ ε N) ≤ 2 ^ Jmax :=
    pow_le_pow_right₀ (by norm_num) (ha ▸ haJ)
  have haJr : (Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) ≤ Jmax := by
    have := ha ▸ haJ; exact_mod_cast this
  have hErrB : Err ≤ (CD * Kshape + 12 * 2 ^ Jmax) * Q ^ (-c') := by
    have h1 : (Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CXFnwSlot β g₀ ε N) *
        Fintype.card Cp + r * 2 ^ Fintype.card (CXFnwSlot β g₀ ε N) + 1 ≤ Kshape := by
      rw [hKshape]
      have hCp : (0 : ℝ) ≤ Fintype.card Cp := Nat.cast_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h2 : (Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CXFnwSlot β g₀ ε N) ≤
          Jmax * 2 ^ Jmax := mul_le_mul haJr h2a (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right h2 hCp, mul_le_mul_of_nonneg_left h2a hr0]
    have h2 := clowF_vdError_le hP hd ε N (Fintype.card (CXFnwSlot β g₀ ε N))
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
          have h5 : 12 * (2 : ℝ) ^ Fintype.card (CXFnwSlot β g₀ ε N) * Q ^ (-1 : ℝ) ≤
              12 * 2 ^ Jmax * Q ^ (-1 : ℝ) := by gcongr
          have h6 : CD * ((Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) *
              2 ^ Fintype.card (CXFnwSlot β g₀ ε N) * Fintype.card Cp +
              r * 2 ^ Fintype.card (CXFnwSlot β g₀ ε N) + 1) * Q ^ (-κD) ≤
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
  have hroot := clowF_root (p := 2 ^ Fintype.card (CXFnwSlot β g₀ ε N)) (P := 2 ^ Jmax)
    Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (ha ▸ haJ))
    (Finset.sum_nonneg fun ω _ => hm ω) hyp.mass_le
    (Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (hX0 ω)) hSXB hQ1 hc'0.le
  unfold cxfnwLowerMean
  rw [hQ]
  refine hshell.trans (le_of_le_of_eq hroot ?_)
  congr 2
  push_cast
  ring

end GelfondSarnak.PisotNumeration
