import GelfondSarnak.PisotNumeration.COstSBoxI

/-!
# Ostrowski sampling: test 4 in Type II

Paper, proof of Proposition `c:ostrowski-sampling`, test 4 in Type II: the separation of the
offset phases `k c_s s m_2^{s−1}(j − j_*) α / B_p` follows from the row independence at one
sample point (`costs_offsep_typeII`); the Weyl means of the offsets (`costs_offset_weyl`, at the
auxiliary scale `N' = N^{2K^4+2}` with `b = 1/(16 K² s)`) are then `≤ Q^{-6}`.  When no sample
point survives, the data measure is empty and test 4 is trivial.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- Test 4 when the hypothesis on the Weyl means is only available for nonempty `J_g`. -/
theorem costs_offset_test' {sh : COstLShape} {ε N : ℝ} (pp : COstSPoly sh) (Jg : Finset ℤ)
    (U : ℕ) {Y : ℝ} (hY : 0 < Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    (hwm : ∀ y ∈ Jg, cupRealMean U (w y) ≤ 2) (A₀ : ℤ) (L : ℕ) (hL : 0 < L)
    (hLY : (L : ℝ) ≤ Y) (hJ : ∀ y ∈ Jg, A₀ ≤ y ∧ y < A₀ + L) (hQ4 : 4 ≤ costlQ ε N)
    (hMY : (⌊N ^ 2⌋₊ : ℝ) ≤ Y * costlQ ε N ^ (-3 : ℝ)) (hC₁ : 20 ≤ sh.C₁)
    (hW : Jg.Nonempty → ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 →
      |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
      ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
        (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ)) :
    ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      costlOffsetMass a sh N (costsData a pp Jg U Y hY.le w hw) j b ℓ ≤
        sh.C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ)) := by
  by_cases hne : Jg.Nonempty
  · exact costs_offset_test pp Jg U hY w hw hwm A₀ L hL hLY hJ hQ4 hMY hC₁ (hW hne)
  · intro j _ b ℓ hℓ0 _
    have hJe : Jg = ∅ := not_nonempty_iff_eq_empty.mp hne
    have h0 : costlOffsetMass a sh N (costsData a pp Jg U Y hY.le w hw) j b ℓ = 0 := by
      unfold costlOffsetMass
      refine Finset.sum_eq_zero fun ι _ => ?_
      exact absurd (costs_atom_mem Jg U ι).1 (Finset.eq_empty_iff_forall_notMem.mp hJe _)
    rw [h0]
    have hQ0 : 0 ≤ costlQ ε N := by linarith
    have : 0 ≤ costlQ ε N ^ (-3 : ℝ) := Real.rpow_nonneg hQ0 _
    have hC : 0 ≤ sh.C₁ := by linarith
    positivity

/-- The Weyl exponent of Type II. -/
def costsBII (s : ℕ) : ℝ := 1 / (16 * (costsK s : ℝ) ^ 2 * s)

theorem costs_two_le_K (s : ℕ) : (2 : ℝ) ≤ costsK s := by
  have : 2 ≤ costsK s := by
    have hpos : 1 ≤ (20 + 4 + s + 1) * (s + 1) ^ 3 * 4 ^ s :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ≤ 10 ^ 6 * (1 + 1) * 1 := by norm_num
      _ ≤ 10 ^ 6 * (1 + 1) * ((20 + 4 + s + 1) * (s + 1) ^ 3 * 4 ^ s) :=
          Nat.mul_le_mul_left _ hpos
      _ = costsK s := by unfold costsK; ring
  exact_mod_cast this

/-- The exponent facts of the Type II offsets. -/
theorem costs_bII_facts {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ costsEpsOff s) :
    0 < costsBII s ∧ costsBII s ≤ 1 / 100 ∧
      (2 * (costsK s : ℝ) ^ 4 + 2) * costsBII s * ((s - 1 - 1 : ℕ) : ℝ) ≤
        (costsK s : ℝ) ^ 2 / 4 ∧
      6 * ε ≤ (2 * (costsK s : ℝ) ^ 4 + 2) * (costsBII s / 2 ^ (s - 1)) ∧
      2 * (2 * (costsK s : ℝ) ^ 4 + 2) ≤ (costsK s : ℝ) ^ 11 ∧
      (costsK s : ℝ) ^ 2 / 4 + 1 < (costsK s : ℝ) ^ 2 := by
  have hK := costs_two_le_K s
  set K : ℝ := (costsK s : ℝ) with hKdef
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hK2 : 4 ≤ K ^ 2 := by nlinarith
  have hK4 : 16 ≤ K ^ 4 := by nlinarith
  have hb0 : 0 < costsBII s := by unfold costsBII; positivity
  refine ⟨hb0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold costsBII
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have hs' : ((s - 1 - 1 : ℕ) : ℝ) ≤ s := by
      have : s - 1 - 1 ≤ s := by omega
      exact_mod_cast this
    unfold costsBII
    rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 * K ^ 4 + 2) * ((s - 1 - 1 : ℕ) : ℝ) ≤ (4 * K ^ 4) * s := by
      have h0 : (0 : ℝ) ≤ ((s - 1 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hKs : 0 ≤ K ^ 2 * s := by positivity
    nlinarith
  · -- `6 ε ≤ 1 / (8 s 2^{s-1}) ≤ (2K^4+2) b / 2^{s-1}`
    have hp : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hX : 1 / (8 * (s : ℝ) * 2 ^ (s - 1)) ≤ (2 * K ^ 4 + 2) * (costsBII s / 2 ^ (s - 1)) := by
      unfold costsBII
      rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hK42 : 16 * K ^ 2 ≤ (2 * K ^ 4 + 2) * 8 := by nlinarith
      have hs0 : 0 ≤ (s : ℝ) * 2 ^ (s - 1) := by positivity
      nlinarith
    have hY : 6 * ε ≤ 1 / (8 * (s : ℝ) * 2 ^ (s - 1)) := by
      unfold costsEpsOff at hεE
      rw [hp, le_div_iff₀ (by positivity)] at hεE
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ ε * s * 2 ^ (s - 1) := by positivity
      nlinarith
    linarith
  · have h7 : 128 ≤ K ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 7; norm_num at this; linarith
    have : K ^ 11 = K ^ 4 * K ^ 7 := by ring
    nlinarith
  · nlinarith

open Classical in
/-- Paper: c:ostrowski-sampling, test 4 in Type II: the Weyl means of the offsets from the row
independence at one point. -/
theorem costs_offsetII {s : ℕ} (hs : 2 ≤ s) (Bp : ℕ) (hBp : 0 < Bp) {Ca J : ℝ} (hJ : 1 ≤ J)
    {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ costsEpsOff s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ {sh : COstLShape} (pp : COstSPoly sh), sh.s = s →
      pp.Bp = Bp → |(pp.cf sh.s : ℝ)| ≤ Ca → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj → ∀ (mm : Fin 2 → ℤ), mm 1 = pp.mm sh.g₀ → ∀ y₀ : ℝ,
      CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha a) mm N (costsK s) y₀ →
      ∀ L : ℕ, N ^ ((costsK s : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ) := by
  obtain ⟨hb0, hb1, hbq, hbε, hb11, hbK⟩ := costs_bII_facts hs hε hεE
  set K : ℝ := (costsK s : ℝ) with hKdef
  set b := costsBII s with hbdef
  have hK := costs_two_le_K s
  have hε1 : ε ≤ 1 / 100 := by
    have : costsEpsOff s ≤ 1 / 100 := by
      unfold costsEpsOff
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    linarith
  obtain ⟨N₁, hN₁, hW⟩ := costs_offset_weyl hs hb0 hb1
  set Cq : ℝ := ((s - 1).factorial : ℝ) * 2 * |Ca| * s * J with hCq
  have ev := (eventually_ge_atTop (max N₁ (max (Bp : ℝ) 1))).and
    (csamp_ev_mul_le Cq (p := K ^ 2 / 4 + 1) (q := K ^ 2) hbK)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh pp hsh hpB hCa hj hjinj mm hmm y₀ hind L hL A₀ j hjs k hk hkQ => ?_⟩
  obtain ⟨hNmax, hNq⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hNB : (Bp : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNmax
  have hN0 : 0 < N := by linarith
  set N' : ℝ := N ^ (2 * K ^ 4 + 2) with hN'
  have hNN' : N ≤ N' := by
    rw [hN']
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (2 * K ^ 4 + 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hN'p : ∀ x : ℝ, N' ^ x = N ^ ((2 * K ^ 4 + 2) * x) := fun x => by
    rw [hN', ← Real.rpow_mul hN0.le]
  -- the Weyl hypothesis at the scale `N'`
  have hsep : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (s - 1).factorial * N' ^ (b * ((s - 1 - 1 : ℕ) : ℝ)) →
      N' ^ (-(1 / 2 : ℝ)) ≤ circleNorm (((q * k * costsOffC pp j : ℤ) : ℝ) * alpha a / pp.Bp) := by
    intro q hq hqN
    set c : ℤ := q * k * (pp.cf sh.s * sh.s * ((pp.jj j : ℤ) - pp.jj sh.jstar)) with hc
    have hΔ : (pp.jj j : ℤ) - pp.jj sh.jstar ≠ 0 := by
      intro h
      have : pp.jj j = pp.jj sh.jstar := by omega
      exact hjs (hjinj this)
    have hc0 : c ≠ 0 := by
      rw [hc]
      refine mul_ne_zero (mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)) hk)
        (mul_ne_zero (mul_ne_zero pp.lead_ne ?_) hΔ)
      have : 1 ≤ sh.s := sh.s_pos
      exact_mod_cast (show sh.s ≠ 0 by omega)
    -- size of `c`
    have hqb : (q : ℝ) ≤ (s - 1).factorial * N ^ (K ^ 2 / 4) := by
      refine hqN.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [hN'p]
      exact Real.rpow_le_rpow_of_exponent_le hN1
        ((le_of_eq (mul_assoc _ _ _).symm).trans hbq)
    have hkb : |(k : ℝ)| ≤ 2 * N := by
      have h1 : ((|k| : ℤ) : ℝ) ≤ (⌈costlQ ε N ^ (9 : ℝ)⌉₊ : ℝ) := by exact_mod_cast hkQ
      rw [Int.cast_abs] at h1
      have hQ9 : costlQ ε N ^ (9 : ℝ) ≤ N := by
        unfold costlQ; rw [← Real.rpow_mul hN0.le]
        calc N ^ (ε * 9) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = N := Real.rpow_one N
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ costlQ ε N ^ (9 : ℝ) by
        unfold costlQ; positivity)
      linarith
    have hΔb : |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)| ≤ J := by
      push_cast
      rw [abs_le]
      have h1 := hj j
      have h2 := hj sh.jstar
      have h3 : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ pp.jj sh.jstar := Nat.cast_nonneg _
      constructor <;> linarith
    have hcN : |(c : ℝ)| ≤ N ^ (K ^ 2) := by
      have e1 : |(c : ℝ)| = (q : ℝ) * |(k : ℝ)| * (|(pp.cf sh.s : ℝ)| * s *
          |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)|) := by
        rw [hc]; push_cast
        rw [abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast, hsh, Nat.abs_cast]
      rw [e1]
      have hCa0 : 0 ≤ |(pp.cf sh.s : ℝ)| := abs_nonneg _
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have h3 : |(pp.cf sh.s : ℝ)| * s * |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)| ≤
          |Ca| * s * J :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hCa.trans (le_abs_self _)) hs0) hΔb
          (abs_nonneg _) (by positivity)
      have h4 : (q : ℝ) * |(k : ℝ)| ≤ (s - 1).factorial * N ^ (K ^ 2 / 4) * (2 * N) :=
        mul_le_mul hqb hkb (abs_nonneg _) (by positivity)
      have h5 : N ^ (K ^ 2 / 4) * N = N ^ (K ^ 2 / 4 + 1) := by
        rw [Real.rpow_add hN0, Real.rpow_one]
      calc (q : ℝ) * |(k : ℝ)| * (|(pp.cf sh.s : ℝ)| * s *
            |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)|)
          ≤ (s - 1).factorial * N ^ (K ^ 2 / 4) * (2 * N) * (|Ca| * s * J) :=
            mul_le_mul h4 h3 (by positivity) (by positivity)
        _ = Cq * N ^ (K ^ 2 / 4 + 1) := by rw [hCq, ← h5]; ring
        _ ≤ N ^ (K ^ 2) := hNq
    have hB0 : Bp ≠ 0 := by omega
    have h := costs_offsep_typeII (a := a) hs mm y₀ hind c hc0 hcN hB0
    have hid : ((c * mm 1 ^ (s - 1) : ℤ) : ℝ) = ((q * k * costsOffC pp j : ℤ) : ℝ) := by
      rw [hmm, hc]; unfold costsOffC; rw [hsh]; push_cast; ring
    rw [hid, ← hpB] at h
    refine le_trans ?_ h
    -- `N'^{-1/2} ≤ N^{-K^4} / B_p`
    rw [hN'p, hpB, le_div_iff₀ (by exact_mod_cast hBp)]
    have e1 : N ^ ((2 * K ^ 4 + 2) * -(1 / 2 : ℝ)) * N = N ^ (-K ^ 4) := by
      rw [← Real.rpow_add_one hN0.ne']; ring_nf
    have e2 : N ^ ((2 * K ^ 4 + 2) * -(1 / 2 : ℝ)) * Bp ≤ N ^ ((2 * K ^ 4 + 2) * -(1 / 2 : ℝ)) * N :=
      mul_le_mul_of_nonneg_left hNB (by positivity)
    rw [e1] at e2
    exact e2
  have hLN' : N' ^ (2 : ℝ) ≤ L := by
    rw [hN'p]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hL
    linarith
  have hmean := hW N' (hNN₁.trans hNN') pp hsh j k hsep L hLN' A₀
  refine hmean.trans ?_
  -- `N'^{-b/2^{s-1}} ≤ Q^{-6}`
  have hQ6 : costlQ ε N ^ (-6 : ℝ) = N ^ (-(6 * ε)) := by
    unfold costlQ; rw [← Real.rpow_mul hN0.le]; ring_nf
  rw [hQ6, hN'p]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

end GelfondSarnak.PisotNumeration.COst
