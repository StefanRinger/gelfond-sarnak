import GelfondSarnak.PisotResidues.ReadPiece
import GelfondSarnak.PisotNumeration.CRankMain

/-!
# Resonant rank sums have a power saving

Paper, proof of Proposition `c:rank-resonance` (and of the criterion (c:rank-congruence)):
for a modulus `g ∣ D` prime to `N_β` and a frequency `κ` with `κ(G_i − 1) ≢ 0 (mod g)` for some
`i`, the sums `∑_{n ≤ X} h(n) e(κz_G(P(n) + b)/g)` with the five standard weights are
`O(X^{1−η})`, uniformly in `b ≥ 0`.

Proof (as in the paper): on success, `z_G(v) ≡ Z^G_w(x_v) (mod D)` (`rank_readZ_actual`); the
reading is a finite piecewise-constant reading on the common torus (`rp_rank_piecewise`); by
Lemma `c:table-modes` the class sums are their Haar averages up to a power error; the Haar
averages vanish because the translation by `a/D`, `a = γ₀^R(β^i − G_i)`, which is a translation
of the common torus since `Tr(cβ^R a) = 0`, multiplies `e(κZ^G_w/g)` by
`e(−κ(−f₀)^R(1 − G_i)/g) ≠ 1` (`ts_haar_zero`); marker failures cost `O(XH^{−c})`
(`crank_fail_uniform`). With `H = β^w ≈ X^{ε}` this is a power saving.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The eigenvalue of the translation is not one. -/
theorem rr_not_dvd {g : ℕ} {f0 κ Gi : ℤ} (hgN : Nat.Coprime g f0.natAbs)
    (hi : ¬ (g : ℤ) ∣ κ * (Gi - 1)) (R : ℕ) : ¬ (g : ℤ) ∣ -(κ * ((-f0) ^ R * (1 - Gi))) := by
  intro h
  have e : -(κ * ((-f0) ^ R * (1 - Gi))) = (-f0) ^ R * (κ * (Gi - 1)) := by ring
  rw [e] at h
  have hcop : IsCoprime (g : ℤ) ((-f0) ^ R) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    exact hgN
  exact hi (hcop.dvd_of_dvd_mul_left h)

/-- `e(0) = 1`. -/
theorem rr_eR_zero : eR 0 = 1 := by simp [eR]

/-- Some coefficient of `s!(P(n) − P(0)) = ∑_l A_l n^{l+1}` is nonzero for a nonconstant `P`. -/
theorem rr_coeff_ne (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (A : Fin P.natDegree → ℤ)
    (hA : ∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) *
      (P.eval ((n + 0 : ℕ) : ℚ) - P.eval ((0 : ℕ) : ℚ)) =
        ∑ l : Fin P.natDegree, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) :
    ∃ l₀, A l₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hconst : ∀ n : ℕ, P.eval (n : ℚ) = P.eval 0 := by
    intro n
    have h := hA n
    simp only [hcon, Int.cast_zero, zero_mul, Finset.sum_const_zero, Nat.add_zero,
      Nat.cast_zero] at h
    have hf : ((P.natDegree.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have := (mul_eq_zero.1 h).resolve_left hf
    linarith
  have hP : P = Polynomial.C (P.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
    intro n
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
    exact hconst n
  have := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_C] at this
  omega

set_option maxHeartbeats 1600000 in
/-- Paper: c:rank-resonance (proof) at a fixed marker width `w`: the resonant sum is bounded by
the table-modes error and the weight of the marker failures. -/
theorem rr_fixed (hW : WeakFiniteness) (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β)
    (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {g : ℕ} (hg0 : 0 < g) (hgD : g ∣ resonanceD β)
    (hgN : Nat.Coprime g (cfprmNβ β)) (κ : ℤ) (i : ℕ)
    (hi : ¬ (g : ℤ) ∣ κ * ((crankG β (fun _ => 1) i : ℤ) - 1)) :
    ∃ (cf Cf K E η₀ ε₀ : ℝ) (n0 wmin Cn : ℕ), 0 < cf ∧ 0 ≤ Cf ∧ 0 ≤ K ∧ 0 ≤ E ∧ 0 < η₀ ∧
      0 < ε₀ ∧ 1 ≤ Cn ∧ 1 ≤ wmin ∧
      ∀ w : ℕ, wmin ≤ w → ∀ X : ℝ, 2 ≤ X → β ^ w ≤ X ^ ε₀ →
        ∀ (weight : Targets.ArithmeticWeight) (b : ℕ),
          ‖∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) *
              eR ((κ : ℝ) * (crankScore β (fun _ => 1) bstar (intEval P n + b) : ℝ) / g)‖ ≤
            K * X * Real.log (2 * X) * ((β ^ w) ^ (-(6 * Cn : ℝ)) + (β ^ w) ^ E * X ^ (-η₀)) +
            2 * ((1 + Real.log (2 * X)) * (n0 + Cf * X * (β ^ w) ^ (-cf))) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hβne : β ≠ 0 := hβ0.ne'
  have hβZ' : ∀ m : ℤ, β ≠ m := fun n h => hβZ n h.symm
  set s := P.natDegree with hsdef
  set D := resonanceD β with hDdef
  have hD : 0 < D := calg_resonanceD_pos hP
  have hm1 : ∀ a ∈ caps β, 0 < (fun _ : ℝ => (1 : ℕ)) a := fun _ _ => Nat.one_pos
  -- traces
  have htr0 : Algebra.trace ℚ (Fld β) c = 1 := by
    have h := htr 0
    rw [rk_G_zero, pow_zero, mul_one] at h
    exact_mod_cast h.symm
  have htri : Algebra.trace ℚ (Fld β) (c * gen β ^ i) =
      (((crankG β (fun _ => 1) i : ℕ) : ℤ) : ℚ) := by
    have h := htr i
    rw [Int.cast_natCast]
    exact_mod_cast h.symm
  -- the terminal data and the reading thresholds
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, ht₀, -, hcmin, hv₀c, hterm⟩ :=
    cTermTerminal_holds hW β hP (c : ℝ) hc
  obtain ⟨wT, hwT⟩ := hterm 1
  have hv₀1 : 2 * v₀ < 1 := lt_of_lt_of_le hv₀c (hcmin 1 (one_mem_caps β))
  obtain ⟨l₁, hl₁⟩ := crank_read hP hm1 bstar c hc ⟨0, fun i _ => htr i⟩ hcmin hv₀ hv₀c
  obtain ⟨l₂, hl₂⟩ := rk_round_lt hP (fun _ => 1) c hc htr hv₀1
  -- failures (a frame of the trivial machine)
  let M₀ : Automaton (⌊β⌋₊ + 1) Unit := ⟨(), fun _ _ => ()⟩
  have Fr : PisotFrame (lowFirst M₀) β :=
    Classical.choice (pisotFrameExists_holds β hP hβZ Unit M₀)
  obtain ⟨cf, Cf, hcf, hCf, wF, hfail⟩ := crank_fail_uniform hW hP hβZ' (c : ℝ) ⟨c, rfl⟩ hc P
    hPint hP1 hlead {0} (Finset.singleton_nonempty 0) M₀ Fr B hε D hD
  obtain ⟨n0, hn0⟩ := crank_eventually_nonneg hP1 hlead
  -- the common torus
  obtain ⟨Cβc, Csize, hCβc, h123, -⟩ := cTermRayTori_holds β hP hβZ' (c : ℝ) ⟨c, rfl⟩ hc
  obtain ⟨Qf, -, -, hQid⟩ := cterm_shift_coeffs P hPint 0
  set A : Fin s → ℤ := fun l => Qf.coeff ((l : ℕ) + 1) with hAdef
  set Amax : ℝ := ∑ l : Fin s, |(A l : ℝ)| with hAmax
  have hAmax0 : 0 ≤ Amax := by positivity
  have hAb : ∀ l, |(A l : ℝ)| ≤ Amax := fun l =>
    Finset.single_le_sum (f := fun l => |(A l : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  obtain ⟨l₀, hl₀⟩ := rr_coeff_ne P hP1 A hQid
  -- the readings are constant off few hyperplanes
  obtain ⟨Cpw, hCpw⟩ := rp_rank_piecewise hP (fun _ => 1) bstar hc.le B t₀ s Csize Amax hAmax0
  -- the modulus exponent and the table modes
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (cTermNβ β : ℝ) hβ
  set Cn : ℕ := ⌈Cpw⌉₊ + e * (cTermA3 β s + 1) + 1 with hCn
  have hCn1 : 1 ≤ Cn := by omega
  obtain ⟨C', η₀, εm, Km, -, hη₀, hεm, hmodes, -⟩ := cTermTableModes_holds β hP hβZ' s hP1 Cn hCn1
  -- the size threshold
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt
    (max 2 ((s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ))) hβ
  set wmin := max (max (max wT l₁) (max wF w₂)) (max l₂ (2 * B.J₀ + 1)) with hwmin
  set ε₀ : ℝ := min εm (1 / (100 * ((cTermA3 β s : ℝ) + 1))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min hεm (by positivity)
  refine ⟨cf, Cf, max Km 0, (((s * (dimP β - 1) + 1) * C' : ℕ) : ℝ), η₀, ε₀, n0, wmin, Cn, hcf,
    hCf, le_max_right _ _, Nat.cast_nonneg _, hη₀, hε₀0, hCn1, by omega, ?_⟩
  intro w hw X hX hHX weight b
  have hwT' : wT ≤ w := by omega
  have hl₁w : l₁ ≤ w := by omega
  have hl₂w : l₂ ≤ w := by omega
  have hwF : wF ≤ w := by omega
  have hw₂w : w₂ ≤ w := by omega
  have hJw : 2 * B.J₀ + 1 ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  have hA31 : 1 ≤ cTermA3 β s := Nat.one_le_iff_ne_zero.mpr (by unfold cTermA3; positivity)
  have hl₁A : l₁ ≤ cTermA3 β s * w := hl₁w.trans (Nat.le_mul_of_pos_left w hA31)
  have hl₂A : l₂ ≤ cTermA3 β s * w := hl₂w.trans (Nat.le_mul_of_pos_left w hA31)
  have hRw : cTermR β s w = cTermA3 β s * w + w := by
    show (cTermA3 β s + 1) * w = _; ring
  have hJ : B.J₀ + cTermA3 β s * w + w / 5 ≤ cTermR β s w := by rw [hRw]; omega
  set H : ℝ := β ^ w with hHdef
  have hHw₂ : β ^ w₂ ≤ H := pow_le_pow_right₀ hβ.le hw₂w
  have hH2 : 2 ≤ H := ((le_max_left _ _).trans hw₂.le).trans hHw₂
  have hHs : (s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ) ≤ H :=
    ((le_max_right _ _).trans hw₂.le).trans hHw₂
  have hH1 : 1 ≤ H := by linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hHεm : H ≤ X ^ εm := hHX.trans
    (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _))
  have hH100 : β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β s + 1))) := by
    refine hHX.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    rw [hε₀]
    exact_mod_cast min_le_right _ _
  set N := ⌊X⌋₊ with hN
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  set R := cTermR β s w with hR
  set Mm : ℕ := Cβc * D * cTermNβ β ^ R with hMm
  set T : ℕ := s.factorial * Mm with hT
  have hMm0 : 0 < Mm := Nat.mul_pos (Nat.mul_pos hCβc hD) (pow_pos (calgNβ_pos (β := β) hβne) R)
  have hT0 : 0 < T := Nat.mul_pos (Nat.factorial_pos _) hMm0
  obtain ⟨a, U, hrep, -, hUB, hP2, -⟩ := h123 D R hD
  obtain ⟨Af, hAf, hTor⟩ := hP2 P hPint 0
  have hAeq : Af = A := cterm_coeffs_unique _ _ fun n => (hAf n).symm.trans (hQid n)
  rw [hAeq] at hTor
  -- the reading on the classes
  set F : Finset ℕ → ZMod D → ℂ := fun mk ζ => if mk.Nonempty then resChar κ g D ζ else 0
    with hFdef
  set xu : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → Fin (dimP β) → ℝ := fun u t =>
    cTermTorusPt a U Mm (intEval P (u + 0) + b) (intEval P 0 + b) A t with hxu
  set f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ := fun u t =>
    F (resMarkers β B D s w (xu u t)) (rankReadZ β (fun _ => 1) bstar c B t₀ s w (xu u t))
    with hfdef
  have hf1 : ∀ u t, ‖f u t‖ ≤ 1 := by
    intro u t
    simp only [hfdef, hFdef]
    split_ifs
    · rw [resChar_norm]
    · simp
  have hpow1 : H ^ Cpw ≤ H ^ Cn := by
    have h1 : H ^ Cpw ≤ H ^ ⌈Cpw⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil _)
    exact h1.trans (pow_le_pow_right₀ hH1 (by omega))
  have hpiece : ∀ u, CTermPiecewise (f u) (H ^ Cn) := by
    intro u
    refine crank_piecewise_mono (hCpw w hw1 a U hUB A hAb Mm _ _ F) ?_
    exact_mod_cast hpow1
  have hTH : (T : ℝ) ≤ H ^ Cn := by
    have hN1 : (cTermNβ β : ℝ) ^ R ≤ (β ^ e) ^ R :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) he.le R
    have hRe : (β ^ e) ^ R = H ^ (e * (cTermA3 β s + 1)) := by
      rw [hHdef, ← pow_mul, ← pow_mul]
      congr 1
      show e * ((cTermA3 β s + 1) * w) = w * (e * (cTermA3 β s + 1))
      ring
    have hTc : (T : ℝ) = ((s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ)) * (cTermNβ β : ℝ) ^ R := by
      rw [hT, hMm]; push_cast; ring
    rw [hTc]
    calc ((s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ)) * (cTermNβ β : ℝ) ^ R ≤
        H * H ^ (e * (cTermA3 β s + 1)) :=
          mul_le_mul hHs (hN1.trans hRe.le) (by positivity) (by positivity)
      _ = H ^ (e * (cTermA3 β s + 1) + 1) := by rw [pow_succ, mul_comm]
      _ ≤ H ^ Cn := pow_le_pow_right₀ hH1 (by omega)
  -- the Haar averages vanish
  have hhaar : ∀ u, cTermHaar (f u) = 0 := by
    intro u
    obtain ⟨α, hαtr, hαsum⟩ := ts_resonant_vec hβne c htr0 i _ htri R
    obtain ⟨y, hy⟩ := ts_shift_solve hβne c hc.ne' hD hMm0 a U hrep α hαtr
    refine ts_haar_zero (f u) ?_ (ts_piecewise_aesm (hpiece u)) (tsShiftParam A l₀ y) _
      (ts_eR_ne_one hg0 (rr_not_dvd hgN hi R)) ?_
    · intro t z
      simp only [hfdef, hxu]
      rw [ts_torus_int, res_succ_int hD, rank_readZ_int hD hβne _ _ _ B ht₀]
    · intro t
      have hx : xu u (t + tsShiftParam A l₀ y) = xu u t + resShiftVec D α := by
        simp only [hxu]
        rw [ts_torus_shift a U Mm _ _ A l₀ hl₀ y t]
        congr 1
        funext k
        rw [hy k]
        rfl
      simp only [hfdef, hFdef]
      rw [hx, res_markers_shift hD]
      split_ifs with hne
      · rw [rank_readZ_shift hD hβne _ _ _ B ht₀ s w _ α hne, hαsum, resChar_sub hD hgD]
      · rw [mul_zero]
  -- the value on actual inputs
  have hval : ∀ n : ℕ, n0 ≤ n →
      (∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D R l
        (cTermPt β c D R ((intEval P (n + 0) + b : ℤ) : ℝ))) →
      eR ((κ : ℝ) * (crankScore β (fun _ => 1) bstar (intEval P n + b) : ℝ) / g) =
        f (n % T) (cTermParam β s T n) := by
    intro n hn hmk
    have hv0 : 0 ≤ intEval P n + b := by
      have := hn0 n hn
      positivity
    set vN := (intEval P n + b).toNat with hvN
    have hvNz : ((vN : ℕ) : ℤ) = intEval P n + b := Int.toNat_of_nonneg hv0
    have hvNr : ((vN : ℕ) : ℝ) = ((intEval P (n + 0) + b : ℤ) : ℝ) := by exact_mod_cast hvNz
    obtain ⟨z, hz⟩ := hTor (b : ℤ) (n % T) n (Nat.mod_modEq n T).symm
    have hy : cTermPt β c D R ((intEval P (n + 0) + b : ℤ) : ℝ) =
        xu (n % T) (cTermParam β s T n) + fun k => (z k : ℝ) := funext hz
    set x := cTermPt β c D R ((vN : ℕ) : ℝ) with hx
    have hxy : x = xu (n % T) (cTermParam β s T n) + fun k => (z k : ℝ) := by rw [hx, hvNr, hy]
    have hsucc : (resMarkers β B D s w x).Nonempty := by
      refine rk_markers_of_lower B D s w x hJ ?_
      rw [hx, hvNr]
      exact hmk
    have hrd := rank_readZ_actual hβ (fun _ => 1) bstar c hc B t₀ (v₀ := v₀) s w vN
      (fun l hl hmk' => by
        obtain ⟨h1, h2, h3, h4, -⟩ := (hwT s w hwT' D hD vN).1 l hl hmk'
        exact ⟨h1, h2, h3, h4⟩)
      (fun l hl h2 h3 => hl₁ vN l (hl₁A.trans hl) h2 h3)
      (fun l hl h3 => hl₂ l (hl₂A.trans hl) _ h3) hsucc
    have hfx : f (n % T) (cTermParam β s T n) =
        F (resMarkers β B D s w x) (rankReadZ β (fun _ => 1) bstar c B t₀ s w x) := by
      simp only [hfdef]
      rw [hxy, res_succ_int hD, rank_readZ_int hD hβne _ _ _ B ht₀]
    rw [hfx, hrd]
    simp only [hFdef]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsucc), resChar_intCast hD hgD, hvNz]
  -- the split into classes and failures
  set good : ℕ → Prop := fun n => n0 ≤ n ∧ ∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D R l
    (cTermPt β c D R ((intEval P (n + 0) + b : ℤ) : ℝ)) with hgood
  set Bad := (Icc 1 N).filter fun n => ¬ good n with hBad
  set act : ℕ → ℂ := fun n => (weight.value n : ℂ) *
    eR ((κ : ℝ) * (crankScore β (fun _ => 1) bstar (intEval P n + b) : ℝ) / g) with hact
  have ha : ∀ n ∈ Icc 1 N, n ∉ Bad → act n = (weight.value n : ℂ) * eR ((fun _ => (0 : ℝ)) n) *
      f (n % T) (cTermParam β s T n) := by
    intro n hnI hnB
    have hg : good n := by
      by_contra hng
      exact hnB (mem_filter.2 ⟨hnI, hng⟩)
    simp only [hact]
    rw [rr_eR_zero, mul_one, hval n hg.1 hg.2]
  have ha1 : ∀ n, ‖act n‖ ≤ |weight.value n| := by
    intro n
    simp only [hact]
    rw [norm_mul, cchar_norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsplit := crank_sum_split N T hT0 (Icc 1 N) subset_rfl weight.value (fun _ => (0 : ℝ))
    act f hf1 (cTermParam β s T) Bad ha ha1
  -- the class sums
  have hcls : ∑ u ∈ range T, ‖∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
      (if n ∈ Icc 1 N then (weight.value n : ℂ) * eR ((fun _ => (0 : ℝ)) n) else 0) *
        f u (cTermParam β s T n)‖ ≤
      Km * X * Real.log (2 * X) * (H ^ (-(6 * Cn : ℝ)) +
        H ^ ((((s * (dimP β - 1) + 1) * C' : ℕ) : ℕ) : ℝ) * X ^ (-η₀)) := by
    have hm := hmodes X hX H hH2 hHεm T hT0 hTH f hf1 (fun u _ => hpiece u) weight 1 N le_rfl hNX
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) hm
    rw [hhaar u, zero_mul, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true (mem_filter.1 hn).1), rr_eR_zero, mul_one]
  -- the weight of the failures
  have hN2X : N ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
  have hBadsub : Bad ⊆ range n0 ∪ (Icc 1 ⌊2 * X⌋₊).filter fun n =>
      ¬ ∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D (cTermR β s w) l
        (cTermPt β c D (cTermR β s w) ((intEval P (n + 0) + b : ℤ) : ℝ)) := by
    intro n hn
    rw [hBad, mem_filter] at hn
    obtain ⟨hnI, hng⟩ := hn
    have hnN := mem_Icc.1 hnI
    by_cases h0 : n0 ≤ n
    · refine mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨hnN.1, hnN.2.trans hN2X⟩, ?_⟩)
      intro hmk
      exact hng ⟨h0, hmk⟩
    · exact mem_union_left _ (mem_range.2 (by omega))
  have hBadcard : (Bad.card : ℝ) ≤ n0 + Cf * X * H ^ (-cf) := by
    have h1 : (Bad.card : ℝ) ≤ ((range n0 ∪ (Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ ∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D (cTermR β s w) l
          (cTermPt β c D (cTermR β s w) ((intEval P (n + 0) + b : ℤ) : ℝ))).card : ℝ) := by
      exact_mod_cast card_le_card hBadsub
    refine h1.trans ?_
    refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
    rw [Nat.cast_add, card_range]
    exact add_le_add le_rfl (hfail w hwF X hX1 hH100 0 (mem_singleton_self 0) b)
  have hBadw : ∑ n ∈ (Icc 1 N).filter (fun n => n ∈ Bad), |weight.value n| ≤
      (1 + Real.log (2 * X)) * (n0 + Cf * X * H ^ (-cf)) := by
    have hfilt : (Icc 1 N).filter (fun n => n ∈ Bad) = Bad := by
      ext n
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
    rw [hfilt]
    have hlog : 0 ≤ 1 + Real.log (2 * X) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); linarith
    calc ∑ n ∈ Bad, |weight.value n| ≤ ∑ _n ∈ Bad, (1 + Real.log (2 * X)) := by
          refine sum_le_sum fun n hn => ?_
          have hnI := (mem_filter.1 hn).1
          have hn' : (n : ℝ) ≤ 2 * X := by
            have : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.1 hnI).2
            linarith
          have := cterm_weight_norm_le hX1 weight n hn'
          rwa [Complex.norm_real, Real.norm_eq_abs] at this
      _ = (Bad.card : ℝ) * (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n0 + Cf * X * H ^ (-cf)) * (1 + Real.log (2 * X)) :=
          mul_le_mul_of_nonneg_right hBadcard hlog
      _ = _ := by ring
  -- conclusion
  have hKm : Km * X * Real.log (2 * X) * (H ^ (-(6 * Cn : ℝ)) +
        H ^ ((((s * (dimP β - 1) + 1) * C' : ℕ) : ℕ) : ℝ) * X ^ (-η₀)) ≤
      max Km 0 * X * Real.log (2 * X) * (H ^ (-(6 * Cn : ℝ)) +
        H ^ ((((s * (dimP β - 1) + 1) * C' : ℕ) : ℕ) : ℝ) * X ^ (-η₀)) := by
    have hL : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have h0 : 0 ≤ X * Real.log (2 * X) * (H ^ (-(6 * Cn : ℝ)) +
        H ^ ((((s * (dimP β - 1) + 1) * C' : ℕ) : ℕ) : ℝ) * X ^ (-η₀)) := by positivity
    have := mul_le_mul_of_nonneg_right (le_max_left Km 0) h0
    linarith
  have h2 : 2 * ∑ n ∈ (Icc 1 N).filter (fun n => n ∈ Bad), |weight.value n| ≤
      2 * ((1 + Real.log (2 * X)) * (n0 + Cf * X * H ^ (-cf))) := by linarith [hBadw]
  exact hsplit.trans (add_le_add (hcls.trans hKm) h2)

/-- The trivial bound `‖∑_{n ≤ X} h(n)u_n‖ ≤ X(1 + log 2X)` for unimodular `u_n`. -/
theorem rr_trivial {X : ℝ} (hX : 2 ≤ X) (weight : Targets.ArithmeticWeight) (φ : ℕ → ℝ) :
    ‖∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * eR (φ n)‖ ≤ X * (1 + Real.log (2 * X)) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hNX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0.le
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _n ∈ Icc 1 ⌊X⌋₊, (1 + Real.log (2 * X)) := by
        refine sum_le_sum fun n hn => ?_
        rw [norm_mul, cchar_norm_eR, mul_one]
        have hn' : (n : ℝ) ≤ 2 * X := by
          have : (n : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (mem_Icc.1 hn).2
          linarith
        exact cterm_weight_norm_le hX1 weight n hn'
    _ = (⌊X⌋₊ : ℝ) * (1 + Real.log (2 * X)) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ X * (1 + Real.log (2 * X)) := by
        have : 0 ≤ 1 + Real.log (2 * X) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); linarith
        exact mul_le_mul_of_nonneg_right hNX this

omit [Fact (IsIntegral ℤ β)] in
/-- `H^{−a} ≤ β^a X^{−aε}` for `H ≥ X^ε/β`, `a ≥ 0`. -/
theorem rr_neg_pow {X ε a H : ℝ} (hβ : 1 < β) (hX : 1 ≤ X) (ha : 0 ≤ a) (hH : X ^ ε ≤ β * H) : H ^ (-a) ≤ β ^ a * X ^ (-(a * ε)) := by
  have hβ0 : 0 < β := by linarith
  have hX0 : 0 < X := by linarith
  have hY : 0 < X ^ ε / β := div_pos (Real.rpow_pos_of_pos hX0 _) hβ0
  have h1 : X ^ ε / β ≤ H := by rw [div_le_iff₀ hβ0]; linarith
  have h2 : H ^ (-a) ≤ (X ^ ε / β) ^ (-a) := Real.rpow_le_rpow_of_nonpos hY h1 (by linarith)
  refine h2.trans (le_of_eq ?_)
  rw [Real.div_rpow (Real.rpow_pos_of_pos hX0 _).le hβ0.le, ← Real.rpow_mul hX0.le,
    Real.rpow_neg hβ0.le, div_eq_mul_inv, inv_inv, mul_comm, mul_neg, mul_comm ε a]

/-- Paper: c:rank-resonance (proof of (c:rank-congruence), resonant frequencies). For a
modulus `g ∣ D` prime to `N_β` and a frequency `κ` with `κ(G_i − 1) ≢ 0 (mod g)` for some `i`,
`∑_{n ≤ X} h(n) e(κz_G(P(n) + b)/g) = O(X^{1−η})` for the five standard weights, uniformly in
`b ≥ 0` (standard convention, (c:rank-trace) from `i₀ = 0`). -/
theorem rank_resonant_bound (hW : WeakFiniteness) (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β)
    (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {g : ℕ} (hg0 : 0 < g) (hgD : g ∣ resonanceD β)
    (hgN : Nat.Coprime g (cfprmNβ β)) (κ : ℤ) (i : ℕ)
    (hi : ¬ (g : ℤ) ∣ κ * ((crankG β (fun _ => 1) i : ℤ) - 1)) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ X : ℝ, 2 ≤ X → ∀ (weight : Targets.ArithmeticWeight) (b : ℕ),
      ‖∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) *
          eR ((κ : ℝ) * (crankScore β (fun _ => 1) bstar (intEval P n + b) : ℝ) / g)‖ ≤
        K * X ^ (1 - η) := by
  obtain ⟨cf, Cf, K, E, η₀, ε₀, n0, wmin, Cn, hcf, hCf, hK, hE, hη₀, hε₀, hCn, -, hfix⟩ :=
    rr_fixed hW hP hβZ bstar c hc htr P hPint hP1 hlead hg0 hgD hgN κ i hi
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set ε₁ : ℝ := min ε₀ (η₀ / (2 * (E + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε₀ (by positivity)
  have hε₁ε₀ : ε₁ ≤ ε₀ := min_le_left _ _
  have hε₁E : ε₁ * E ≤ η₀ / 2 := by
    have h1 : ε₁ ≤ η₀ / (2 * (E + 1)) := min_le_right _ _
    have h2 : ε₁ * (E + 1) ≤ η₀ / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (E + 1))] at h1
      linarith
    nlinarith
  have hCn0 : (0 : ℝ) < Cn := by exact_mod_cast hCn
  set η₂ : ℝ := min (min (6 * Cn * ε₁) (η₀ / 2)) (min (min (cf * ε₁) ε₁) 1) with hη₂
  have hη₂0 : 0 < η₂ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) hε₁0) one_pos)
  have hη₂a : η₂ ≤ 6 * Cn * ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂b : η₂ ≤ η₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₂c : η₂ ≤ cf * ε₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη₂d : η₂ ≤ ε₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη₂1 : η₂ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨CA, hCA0, hCA⟩ := cterm_log_pow_bound 1 (b := η₂ / 2) (by positivity) (by linarith)
  set C₁ : ℝ := K * (β ^ (6 * Cn : ℝ) + 1) + 2 * (n0 + Cf * β ^ cf) + β ^ wmin with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨η₂ / 2, C₁ * CA, by positivity, by positivity, fun X hX weight b => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set L := Real.log (2 * X) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hXη : 0 < X ^ (-η₂) := Real.rpow_pos_of_pos hX0 _
  have hX1η : 1 ≤ X * X ^ (-η₂) := by
    have e : X * X ^ (-η₂) = X ^ (1 + -η₂) := by rw [Real.rpow_add hX0, Real.rpow_one]
    rw [e]
    exact Real.one_le_rpow hX1 (by linarith)
  -- the bound `‖∑‖ ≤ C₁ X (1 + L) X^{−η₂}`
  have hmain : ‖∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) *
      eR ((κ : ℝ) * (crankScore β (fun _ => 1) bstar (intEval P n + b) : ℝ) / g)‖ ≤
      C₁ * (X * (1 + L) * X ^ (-η₂)) := by
    set w := ⌊ε₁ * Real.logb β X⌋₊ with hw
    have h0 : 0 ≤ X * (1 + L) * X ^ (-η₂) := by positivity
    by_cases hww : wmin ≤ w
    · obtain ⟨hHX, hXH⟩ := crank_width hβ hX1 hε₁0.le
      rw [← hw] at hHX hXH
      have hH0 : 0 < β ^ w := pow_pos hβ0 w
      have hHX0 : β ^ w ≤ X ^ ε₀ :=
        hHX.trans (Real.rpow_le_rpow_of_exponent_le hX1 hε₁ε₀)
      have hb := hfix w hww X hX hHX0 weight b
      have e1 : (β ^ w) ^ (-(6 * Cn : ℝ)) ≤ β ^ (6 * Cn : ℝ) * X ^ (-η₂) := by
        refine (rr_neg_pow hβ hX1 (by positivity) hXH).trans ?_
        exact mul_le_mul_of_nonneg_left (crank_rpow_anti hX1 hη₂a) (by positivity)
      have e2 : (β ^ w) ^ E * X ^ (-η₀) ≤ X ^ (-η₂) := by
        have h1 : (β ^ w) ^ E ≤ (X ^ ε₁) ^ E := Real.rpow_le_rpow hH0.le hHX hE
        rw [← Real.rpow_mul hX0.le] at h1
        calc (β ^ w) ^ E * X ^ (-η₀) ≤ X ^ (ε₁ * E) * X ^ (-η₀) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = X ^ (ε₁ * E + -η₀) := (Real.rpow_add hX0 _ _).symm
          _ ≤ X ^ (-η₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have e3 : (β ^ w) ^ (-cf) ≤ β ^ cf * X ^ (-η₂) := by
        refine (rr_neg_pow hβ hX1 hcf.le hXH).trans ?_
        exact mul_le_mul_of_nonneg_left (crank_rpow_anti hX1 hη₂c) (by positivity)
      have t1 : K * X * L * ((β ^ w) ^ (-(6 * Cn : ℝ)) + (β ^ w) ^ E * X ^ (-η₀)) ≤
          K * (β ^ (6 * Cn : ℝ) + 1) * (X * (1 + L) * X ^ (-η₂)) := by
        have h1 : (β ^ w) ^ (-(6 * Cn : ℝ)) + (β ^ w) ^ E * X ^ (-η₀) ≤
            (β ^ (6 * Cn : ℝ) + 1) * X ^ (-η₂) := by linarith
        have h2 : K * X * L ≤ K * X * (1 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc K * X * L * ((β ^ w) ^ (-(6 * Cn : ℝ)) + (β ^ w) ^ E * X ^ (-η₀)) ≤
            K * X * (1 + L) * ((β ^ (6 * Cn : ℝ) + 1) * X ^ (-η₂)) := by
              apply mul_le_mul h2 h1 (by positivity) (by positivity)
          _ = _ := by ring
      have t2 : 2 * ((1 + L) * (n0 + Cf * X * (β ^ w) ^ (-cf))) ≤
          2 * (n0 + Cf * β ^ cf) * (X * (1 + L) * X ^ (-η₂)) := by
        have h1 : (n0 : ℝ) ≤ n0 * (X * X ^ (-η₂)) := le_mul_of_one_le_right (by positivity) hX1η
        have h2 : Cf * X * (β ^ w) ^ (-cf) ≤ Cf * β ^ cf * (X * X ^ (-η₂)) := by
          have := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ Cf * X)
          linarith
        have h3 : (n0 : ℝ) + Cf * X * (β ^ w) ^ (-cf) ≤ (n0 + Cf * β ^ cf) * (X * X ^ (-η₂)) := by
          linarith
        have h4 : 0 ≤ 1 + L := by linarith
        calc 2 * ((1 + L) * (n0 + Cf * X * (β ^ w) ^ (-cf))) ≤
            2 * ((1 + L) * ((n0 + Cf * β ^ cf) * (X * X ^ (-η₂)))) := by gcongr
          _ = _ := by ring
      have hβw : 0 ≤ β ^ wmin * (X * (1 + L) * X ^ (-η₂)) := by positivity
      calc _ ≤ _ := hb
        _ ≤ K * (β ^ (6 * Cn : ℝ) + 1) * (X * (1 + L) * X ^ (-η₂)) +
            2 * (n0 + Cf * β ^ cf) * (X * (1 + L) * X ^ (-η₂)) := add_le_add t1 t2
        _ ≤ C₁ * (X * (1 + L) * X ^ (-η₂)) := by rw [hC₁]; nlinarith
    · push Not at hww
      have hsmall := crank_width_small hβ hX1 hε₁0.le hww
      have h1 : 1 ≤ β ^ wmin * X ^ (-η₂) := by
        have h2 : X ^ η₂ ≤ X ^ ε₁ := Real.rpow_le_rpow_of_exponent_le hX1 hη₂d
        rw [Real.rpow_neg hX0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hX0 _),
          one_mul]
        linarith
      have htriv := rr_trivial hX weight
        (fun n => (κ : ℝ) * (crankScore β (fun _ => 1) bstar (intEval P n + b) : ℝ) / g)
      have hXL : 0 ≤ X * (1 + L) := by positivity
      calc _ ≤ X * (1 + L) := htriv
        _ ≤ X * (1 + L) * (β ^ wmin * X ^ (-η₂)) := le_mul_of_one_le_right hXL h1
        _ = β ^ wmin * (X * (1 + L) * X ^ (-η₂)) := by ring
        _ ≤ C₁ * (X * (1 + L) * X ^ (-η₂)) := by
            refine mul_le_mul_of_nonneg_right ?_ h0
            rw [hC₁]
            have : 0 ≤ K * (β ^ (6 * Cn : ℝ) + 1) + 2 * (n0 + Cf * β ^ cf) := by positivity
            linarith
  -- the logarithm
  have hlog := hCA X hX
  rw [pow_one] at hlog
  calc _ ≤ C₁ * (X * (1 + L) * X ^ (-η₂)) := hmain
    _ ≤ C₁ * (X * (CA * X ^ (η₂ / 2)) * X ^ (-η₂)) := by gcongr
    _ = C₁ * CA * (X * (X ^ (η₂ / 2) * X ^ (-η₂))) := by ring
    _ = C₁ * CA * X ^ (1 - η₂ / 2) := by
        congr 1
        rw [show (1 : ℝ) - η₂ / 2 = 1 + (η₂ / 2 + -η₂) by ring, Real.rpow_add hX0, Real.rpow_one,
          Real.rpow_add hX0]

end GelfondSarnak.PisotResidues
