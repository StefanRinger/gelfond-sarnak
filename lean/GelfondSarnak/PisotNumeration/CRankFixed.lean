import GelfondSarnak.PisotNumeration.CRankGood

/-!
# The rank character sum at a fixed marker width

Paper, Appendix `pisot.tex`, proof of Theorem `c:rank-character`, at a fixed width `w` of the
marker bands (`H = β^w`): the rank sum is the case-(P) sum against the reading of the
corrections on the common torus, up to the failures; the reading is smoothed on each class and
its modes are twisted case-(P) sums. The result (`crank_fixed`) is

`|∑ w(n)e(Q(n) + ∑θ_j z_G(P(n+j)+b_j))| ≤ c_H H^{−6C}X(1 + log 2X)`
`  + H^{E_M}(4K_m X^{1−c₀}(1 + log 2X)^A + C_P X log(2X)^6 X^{−c₂‖Dθ_{j₀}‖²})`
`  + 2(1 + log 2X)(n₀ + |S|C_f X H^{−c_f})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Arithmetic Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The rank summand is the case-(P) summand times the product of the corrections. -/
theorem crank_good_eq {Sa : Type} [Fintype Sa] [DecidableEq Sa] {M : Automaton (⌊β⌋₊ + 1) Sa}
    (St : CTermSetup β M) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (S : Finset ℕ) (w : ℕ)
    (θ : ℕ → ℝ) (q : ℝ) (v : ℕ → ℤ) (y : ℕ → Fin (dimP β) → ℝ)
    (hphi : ∀ j ∈ S, crankPhi St m bstar w (θ j) (y j) =
      eR (θ j * ((crankScore β m bstar (v j) - (pisotScore β c (v j) : ℤ) : ℤ) : ℝ))) :
    eR (q + ∑ j ∈ S, θ j * (crankScore β m bstar (v j) : ℝ)) =
      eR (q + ∑ j ∈ S, θ j * (pisotScore β c (v j) : ℝ)) *
        ∏ j ∈ S, crankPhi St m bstar w (θ j) (y j) := by
  rw [Finset.prod_congr rfl hphi, ← crank_eR_sum, ← crank_eR_add, add_assoc,
    ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

open Classical in
/-- Paper: c:rank-character (proof) at a fixed marker width. -/
theorem crank_fixed (hW : WeakFiniteness) (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β)
    (m : ℝ → ℕ) (hm : ∀ a ∈ caps β, 0 < m a) (bstar : ℝ → ℕ → ℤ) (c : Fld β)
    (hc : 0 < (c : ℝ)) (htr : CRankTrace β m c) (P : Polynomial ℚ) (hPint : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (k : ℕ) (hcaseP : PisotCharacterBound β (c : ℝ) P S (max k P.natDegree)) :
    ∃ (c₂ CP cf Cf cH Km c0 : ℝ) (A EM ET n0 wmin Cn : ℕ), 0 < c₂ ∧ 0 ≤ CP ∧ 0 < cf ∧
      0 ≤ Cf ∧ 0 < cH ∧ 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧ 1 ≤ ET ∧ 1 ≤ Cn ∧ 1 ≤ wmin ∧
      ∀ w : ℕ, wmin ≤ w → ∀ X : ℝ, 2 ≤ X →
        β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) →
        (β ^ w) ^ ET ≤ X ^ (1 / 8 : ℝ) →
        ∀ (weight : Targets.ArithmeticWeight) (cut : Targets.ProgressionCut),
          1 ≤ cut.lower → cut.upper ≤ X →
          ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k → ∀ j₀ ∈ S,
            ‖∑ n ∈ cut.indices ⌊X⌋₊, (weight.value n : ℂ) *
                eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j *
                  (crankScore β m bstar (intEval P (n + j) + b j) : ℝ))‖ ≤
              cH * ((β ^ w) ^ (6 * Cn))⁻¹ * (X * (1 + Real.log (2 * X))) +
              (β ^ w) ^ EM * (4 * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A) +
                CP * X * Real.log (2 * X) ^ 6 *
                  X ^ (-(c₂ * distZ ((resonanceD β : ℝ) * θ j₀) ^ 2))) +
              2 * ((1 + Real.log (2 * X)) * (n0 + S.card * (Cf * X * (β ^ w) ^ (-cf)))) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hβZ' : ∀ m : ℤ, β ≠ m := fun n h => hβZ n h.symm
  have hd : 2 ≤ dimP β := two_le_dimP hβZ
  set s := P.natDegree with hsdef
  -- the terminal data and the reading threshold
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, -, -, hcmin, hv₀c, hterm⟩ :=
    cTermTerminal_holds hW β hP (c : ℝ) hc
  obtain ⟨wT, hwT⟩ := hterm 1
  have hv₀1 : 2 * v₀ < 1 := lt_of_lt_of_le hv₀c (hcmin 1 (one_mem_caps β))
  obtain ⟨l₁, hl₁⟩ := crank_read hP hm bstar c hc htr hcmin hv₀ hv₀c
  -- the setup (a frame of the trivial machine)
  let M₀ : Automaton (⌊β⌋₊ + 1) Unit := ⟨(), fun _ _ => ()⟩
  have Fr : PisotFrame (lowFirst M₀) β := Classical.choice (pisotFrameExists_holds β hP hβZ Unit M₀)
  set St : CTermSetup β M₀ := ⟨Fr, B, t₀, (c : ℝ), s, 0⟩ with hSt
  set D := St.D0 with hDdef
  have hD : 0 < D := Fr.D0_pos (Nat.succ_pos _)
  -- the common torus
  obtain ⟨Cβc, Csize, hCβc, h123, -⟩ := cTermRayTori_holds β hP hβZ' (c : ℝ) ⟨c, rfl⟩ hc
  choose Qf hQdeg hQev hQid using fun j => cterm_shift_coeffs P hPint j
  set Amax : ℝ := ∑ j ∈ S, ∑ l ∈ range s, |(((Qf j).coeff (l + 1) : ℤ) : ℝ)| with hAmax
  have hAmax0 : 0 ≤ Amax := by positivity
  obtain ⟨Cpw, hCpw⟩ := crank_phi_piecewise hP St hc m bstar Csize Amax hAmax0
  -- failures
  obtain ⟨cf, Cf, hcf, hCf, wF, hfail⟩ := crank_fail_uniform hW hP hβZ' (c : ℝ) ⟨c, rfl⟩ hc P
    hPint hP1 hlead S hS M₀ Fr B hε D hD
  obtain ⟨n0, hn0⟩ := crank_eventually_nonneg hP1 hlead
  -- case (P)
  obtain ⟨c₂, hc₂, CP, hCP, hcase⟩ := hcaseP
  -- the modulus exponent
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (cTermNβ β : ℝ) hβ
  set Cn : ℕ := ⌈Cpw⌉₊ + S.card + e * (cTermA3 β s + 1) + 1 with hCn
  have hCn1 : 1 ≤ Cn := by omega
  obtain ⟨Km, c0, cH, A, EM, ET, hKm, hc0, hc08, hcH, hET1, hmodes⟩ :=
    crank_modes_global (β := β) s hP1 hd Cn hCn1
  -- the size threshold
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt
    (max 2 ((s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ))) hβ
  set wmin := max (max (max wT l₁) (max wF w₂)) (2 * B.J₀ + 1) with hwmin
  refine ⟨c₂, CP, cf, Cf, cH, Km, c0, A, EM, ET, n0, wmin, Cn, hc₂, hCP, hcf, hCf, hcH, hKm,
    hc0, hc08, hET1, hCn1, by omega, ?_⟩
  intro w hw X hX hHX hHET weight cut hlow hup b θ Q hQ j₀ hj₀
  have hwT' : wT ≤ w := by omega
  have hl₁w : l₁ ≤ w := by omega
  have hwF : wF ≤ w := by omega
  have hw₂w : w₂ ≤ w := by omega
  have hJw : 2 * B.J₀ + 1 ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  have hA31 : 1 ≤ cTermA3 β s := Nat.one_le_iff_ne_zero.mpr (by unfold cTermA3; positivity)
  have hl₁A : l₁ ≤ cTermA3 β s * w := hl₁w.trans (Nat.le_mul_of_pos_left w hA31)
  have hJ : B.J₀ + cTermA3 β s * w + w / 5 ≤ St.R w := by
    have e : St.R w = cTermA3 β s * w + w := by
      show (cTermA3 β s + 1) * w = _; ring
    rw [e]; omega
  set H : ℝ := β ^ w with hHdef
  have hHw₂ : β ^ w₂ ≤ H := pow_le_pow_right₀ hβ.le hw₂w
  have hH2 : 2 ≤ H := ((le_max_left _ _).trans hw₂.le).trans hHw₂
  have hHs : (s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ) ≤ H :=
    ((le_max_right _ _).trans hw₂.le).trans hHw₂
  have hH1 : 1 ≤ H := by linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set N := ⌊X⌋₊ with hN
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  set I := cut.indices N with hI
  have hIsub : I ⊆ Icc 1 N := by
    rw [hI]; unfold Targets.ProgressionCut.indices; exact filter_subset _ _
  set R := St.R w with hR
  set Mm : ℕ := Cβc * D * cTermNβ β ^ R with hMm
  set T : ℕ := s.factorial * Mm with hT
  have hβne : β ≠ 0 := hβ0.ne'
  have hT0 : 0 < T := Nat.mul_pos (Nat.factorial_pos _)
    (Nat.mul_pos (Nat.mul_pos hCβc hD) (pow_pos (calgNβ_pos (β := β) hβne) R))
  obtain ⟨a, U, -, -, hUB, hP2, -⟩ := h123 D R hD
  choose Af hAf hTor using hP2 P hPint
  have hAeq : ∀ j, Af j = fun l : Fin s => (Qf j).coeff ((l : ℕ) + 1) := fun j =>
    cterm_coeffs_unique _ _ fun n => (hAf j n).symm.trans (hQid j n)
  have hAb : ∀ j ∈ S, ∀ l, |(Af j l : ℝ)| ≤ Amax := by
    intro j hj l
    rw [hAeq j]
    dsimp only
    have h1 : |(((Qf j).coeff ((l : ℕ) + 1) : ℤ) : ℝ)| ≤
        ∑ l' ∈ range s, |(((Qf j).coeff (l' + 1) : ℤ) : ℝ)| :=
      Finset.single_le_sum (f := fun l' : ℕ => |(((Qf j).coeff (l' + 1) : ℤ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 l.2)
    have h2 : ∑ l' ∈ range s, |(((Qf j).coeff (l' + 1) : ℤ) : ℝ)| ≤ Amax :=
      Finset.single_le_sum (f := fun j' => ∑ l' ∈ range s, |(((Qf j').coeff (l' + 1) : ℤ) : ℝ)|)
        (fun _ _ => by positivity) hj
    exact h1.trans h2
  -- the readings on the classes
  set f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ := fun u t => ∏ j ∈ S,
    crankPhi St m bstar w (θ j)
      (cTermTorusPt a U Mm (intEval P (u + j) + b j) (intEval P j + b j) (Af j) t) with hf
  have hf1 : ∀ u t, ‖f u t‖ ≤ 1 := fun u t =>
    crank_prod_norm_le S _ (fun j t => crank_phi_norm_le _ _ _ _ _ _) t
  have hpow1 : (S.card : ℝ) * H ^ Cpw ≤ H ^ Cn := by
    have h1 : H ^ Cpw ≤ H ^ ⌈Cpw⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil _)
    have h2 : (S.card : ℝ) ≤ H ^ S.card :=
      (cterm_le_two_pow _).trans (pow_le_pow_left₀ (by norm_num) hH2 _)
    have h3 : H ^ S.card * H ^ ⌈Cpw⌉₊ ≤ H ^ Cn := by
      rw [← pow_add]; exact pow_le_pow_right₀ hH1 (by omega)
    have h0 : 0 ≤ H ^ Cpw := by positivity
    calc (S.card : ℝ) * H ^ Cpw ≤ H ^ S.card * H ^ ⌈Cpw⌉₊ :=
          mul_le_mul h2 h1 h0 (by positivity)
      _ ≤ _ := h3
  have hpiece : ∀ u < T, CTermPiecewise (f u) (H ^ Cn) := by
    intro u _
    refine crank_piecewise_mono (crank_piecewise_prod S _ (H ^ Cpw) fun j hj =>
      hCpw w hw1 a U hUB (Af j) (hAb j hj) Mm _ _ (θ j)) ?_
    exact_mod_cast hpow1
  have hTH : (T : ℝ) ≤ H ^ Cn := by
    have hN1 : (cTermNβ β : ℝ) ^ R ≤ (β ^ e) ^ R :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) he.le R
    have hRw : (β ^ e) ^ R = H ^ (e * (cTermA3 β s + 1)) := by
      rw [hHdef, ← pow_mul, ← pow_mul]
      congr 1
      show e * ((cTermA3 β s + 1) * w) = w * (e * (cTermA3 β s + 1))
      ring
    have hTc : (T : ℝ) = ((s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ)) * (cTermNβ β : ℝ) ^ R := by
      rw [hT, hMm]; push_cast; ring
    rw [hTc]
    calc ((s.factorial : ℝ) * (Cβc : ℝ) * (D : ℝ)) * (cTermNβ β : ℝ) ^ R ≤
        H * H ^ (e * (cTermA3 β s + 1)) :=
          mul_le_mul hHs (hN1.trans hRw.le) (by positivity) (by positivity)
      _ = H ^ (e * (cTermA3 β s + 1) + 1) := by rw [pow_succ, mul_comm]
      _ ≤ H ^ Cn := pow_le_pow_right₀ hH1 (by omega)
  -- the twisted weight
  set ψ : ℕ → ℝ := fun n => ∑ j ∈ S, θ j * (pisotScore β c (intEval P (n + j) + b j) : ℝ)
    with hψ
  set W : ℕ → ℂ := fun n =>
    if n ∈ I then (weight.value n : ℂ) * eR (Q.eval (n : ℝ) + ψ n) else 0 with hWdef
  have hW : ∀ n, ‖W n‖ ≤ (cTermMaj weight).value n := by
    intro n
    simp only [hWdef]
    split_ifs
    · rw [norm_mul, cchar_norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact cterm_maj_abs weight n
    · rw [norm_zero]; exact cterm_maj_nonneg weight n
  set M₁ : ℝ := CP * X * Real.log (2 * X) ^ 6 *
    X ^ (-(c₂ * distZ ((resonanceD β : ℝ) * θ j₀) ^ 2)) with hM₁def
  have hM₁ : ∀ u < T, ∀ kk : Fin s × Fin (dimP β - 1) → ℤ,
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % T = u),
        W n * ePhase (dotR kk (cTermParam β s T n))‖ ≤ M₁ := fun u hu kk =>
    crank_class_twist s hP1 k N I hIsub weight.value ψ Q hQ M₁
      (fun Q' hQ' => hcase X hX weight cut hlow hup b θ Q' hQ' j₀ hj₀) T hT0 u hu kk
  have hsmooth := hmodes X H T hX hH2 hT0 hTH hHET f hf1 hpiece weight 1 N hNX W hW M₁ hM₁
  -- good inputs and failures
  set good : ℕ → Prop := fun n => n0 ≤ n ∧ ∀ j ∈ S, ∃ l ∈ cTermLowerBand β s w,
    cTermMarkerTest B D (cTermR β s w) l
      (cTermPt β c D (cTermR β s w) ((intEval P (n + j) + b j : ℤ) : ℝ)) with hgood
  set Bad := I.filter fun n => ¬ good n with hBad
  set act : ℕ → ℂ := fun n => (weight.value n : ℂ) *
    eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (crankScore β m bstar (intEval P (n + j) + b j) : ℝ))
    with hact
  have ha : ∀ n ∈ I, n ∉ Bad → act n = (weight.value n : ℂ) * eR (Q.eval (n : ℝ) + ψ n) *
      f (n % T) (cTermParam β s T n) := by
    intro n hnI hnB
    have hg : good n := by
      by_contra hng
      exact hnB (mem_filter.2 ⟨hnI, hng⟩)
    obtain ⟨hn0n, hmk⟩ := hg
    simp only [hact, hf, mul_assoc]
    congr 1
    refine crank_good_eq St m bstar c S w θ (Q.eval (n : ℝ))
      (fun j => intEval P (n + j) + b j) _ fun j hj => ?_
    have hv0 : 0 ≤ intEval P (n + j) + b j := by
      have := hn0 (n + j) (by omega)
      positivity
    set vN := (intEval P (n + j) + b j).toNat with hvN
    have hvNz : ((vN : ℕ) : ℤ) = intEval P (n + j) + b j := Int.toNat_of_nonneg hv0
    have hvNr : ((vN : ℕ) : ℝ) = ((intEval P (n + j) + b j : ℤ) : ℝ) := by exact_mod_cast hvNz
    obtain ⟨z, hz⟩ := hTor j (b j) (n % T) n (Nat.mod_modEq n T).symm
    have hy : cTermPt β c D R ((intEval P (n + j) + b j : ℤ) : ℝ) =
        cTermTorusPt a U Mm (intEval P (n % T + j) + b j) (intEval P j + b j) (Af j)
          (cTermParam β s T n) + fun k => (z k : ℝ) := funext hz
    have hpart := (hwT s w hwT' D hD vN).1
    have hact' := crank_phi_actual St m bstar c rfl v₀ hv₀1 w (θ j) vN hl₁A hJ
      (fun l hl hmk => by
        obtain ⟨-, h1, h2, h3, -⟩ := hpart l hl hmk
        exact ⟨h1, h2, h3⟩)
      (fun l hl h2 h3 => hl₁ vN l hl h2 h3)
      (by
        obtain ⟨l, hl, hmk'⟩ := hmk j hj
        refine ⟨l, hl, ?_⟩
        rw [hvNr]
        exact hmk')
    rw [← crank_phi_int St m bstar w (θ j) _ z, ← hy, ← hvNr, hact', hvNz]
  have ha1 : ∀ n, ‖act n‖ ≤ |weight.value n| := by
    intro n
    simp only [hact]
    rw [norm_mul, cchar_norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsplit := crank_sum_split N T hT0 I hIsub weight.value (fun n => Q.eval (n : ℝ) + ψ n)
    act f hf1 (cTermParam β s T) Bad ha ha1
  -- the weight of the failures
  have hN2X : N ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
  have hBadsub : Bad ⊆ range n0 ∪ S.biUnion (fun j => (Icc 1 ⌊2 * X⌋₊).filter fun n =>
      ¬ ∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D (cTermR β s w) l
        (cTermPt β c D (cTermR β s w) ((intEval P (n + j) + b j : ℤ) : ℝ))) := by
    intro n hn
    rw [hBad, mem_filter] at hn
    obtain ⟨hnI, hng⟩ := hn
    have hnN := mem_Icc.1 (hIsub hnI)
    by_cases h0 : n0 ≤ n
    · obtain ⟨j, hj, hnot⟩ : ∃ j ∈ S, ¬ ∃ l ∈ cTermLowerBand β s w,
          cTermMarkerTest B D (cTermR β s w) l
            (cTermPt β c D (cTermR β s w) ((intEval P (n + j) + b j : ℤ) : ℝ)) := by
        by_contra hcon
        push Not at hcon
        exact hng ⟨h0, fun j hj => by
          by_contra h'
          push Not at h'
          obtain ⟨l, hl, hmk⟩ := hcon j hj
          exact h' l hl hmk⟩
      exact mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_filter.2
        ⟨mem_Icc.2 ⟨hnN.1, hnN.2.trans hN2X⟩, hnot⟩⟩)
    · exact mem_union_left _ (mem_range.2 (by omega))
  have hBadcard : (Bad.card : ℝ) ≤ n0 + S.card * (Cf * X * H ^ (-cf)) := by
    have h1 : (Bad.card : ℝ) ≤ ((range n0 ∪ S.biUnion (fun j => (Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ ∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D (cTermR β s w) l
          (cTermPt β c D (cTermR β s w) ((intEval P (n + j) + b j : ℤ) : ℝ)))).card : ℝ) := by
      exact_mod_cast card_le_card hBadsub
    refine h1.trans ?_
    refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
    rw [Nat.cast_add, card_range]
    refine add_le_add le_rfl ?_
    have hF : ∀ j ∈ S, ((((Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ ∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D (cTermR β s w) l
          (cTermPt β c D (cTermR β s w) ((intEval P (n + j) + b j : ℤ) : ℝ))).card : ℕ) : ℝ) ≤
        Cf * X * H ^ (-cf) := fun j hj => hfail w hwF X hX1 hHX j hj (b j)
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum hF).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have hBadw : ∑ n ∈ I.filter (fun n => n ∈ Bad), |weight.value n| ≤
      (1 + Real.log (2 * X)) * (n0 + S.card * (Cf * X * H ^ (-cf))) := by
    have hfilt : I.filter (fun n => n ∈ Bad) = Bad := by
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
            have : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.1 (hIsub hnI)).2
            linarith
          have := cterm_weight_norm_le hX1 weight n hn'
          rwa [Complex.norm_real, Real.norm_eq_abs] at this
      _ = (Bad.card : ℝ) * (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n0 + S.card * (Cf * X * H ^ (-cf))) * (1 + Real.log (2 * X)) :=
          mul_le_mul_of_nonneg_right hBadcard hlog
      _ = _ := by ring
  have hmaj := cterm_maj_sum_log hX1 weight 1 N le_rfl hNX
  have hcoef : 0 ≤ cH * (H ^ (6 * Cn))⁻¹ := by positivity
  have hfin := mul_le_mul_of_nonneg_left hmaj hcoef
  calc ‖∑ n ∈ I, act n‖ ≤ _ := hsplit
    _ ≤ (cH * (H ^ (6 * Cn))⁻¹ * ∑ n ∈ Icc 1 N, (cTermMaj weight).value n +
          H ^ EM * (4 * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A) + M₁)) +
        2 * ((1 + Real.log (2 * X)) * (n0 + S.card * (Cf * X * H ^ (-cf)))) :=
          add_le_add hsmooth (by linarith [hBadw])
    _ ≤ _ := by linarith

end GelfondSarnak.PisotNumeration
