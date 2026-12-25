import GelfondSarnak.PisotNumeration.CQuadTorus
import GelfondSarnak.PisotNumeration.CQuadZ
import GelfondSarnak.PisotNumeration.CRankMain

/-!
# Positive-norm `S` at a fixed smoothing scale

Paper, Appendix `pisot.tex`, proof of Theorem `c:quadratic-character` for positive norm:
"`S = 2Z − e_0`. [...] smooth the factor `e(−∑_jθ_je_0(P(n+j)+b_j))` by product Fejér kernels
[...] The boundary majorant and kernel tail therefore have mean `O(K^{−1/2} + K^sX^{−c₁})`. Each
of the `O(K^s)` remaining modes is a polynomial twist of the positive character with
frequencies `2θ_j`."

At the scale `H = β^w` (`cquad_pos_fixed`): on the classes `n ≡ u (mod s!L)` the factor is the
product of the readings `classRead` on the common torus (`CQuadTorus.lean`), constant off a
fixed number of hyperplanes; the grid Fejér smoothing of `crank_modes_global`
(Lemma `c:table-modes`) leaves the error `c_H H^{−6}X(1 + log 2X)`, the nonconstant modes
against the majorant `H^{E_M}·4K_mX^{1−c₀}(1 + log 2X)^A`, and every mode against the twisted
weight is a case-(P) sum for `Z = z_+(·/1)` with frequencies `2θ_j` and a twist of degree
`≤ max(k, s)` (`crank_class_twist`). Initially negative inputs cost `2(1 + log 2X)n₀`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset Polynomial

/-- `∑_{(l,p)} [p = p₀]c_l t_{l,p} = ∑_l c_l t_{l,p₀}`. -/
theorem cq_sum_Av {s d : ℕ} (p₀ : Fin d) (c : Fin s → ℝ) (t : Fin s × Fin d → ℝ) :
    ∑ lp : Fin s × Fin d, (if lp.2 = p₀ then c lp.1 else 0) * t lp = ∑ l, c l * t (l, p₀) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq' univ p₀]
  simp

open Classical in
/-- Paper: c:quadratic-character (proof, positive norm) at the smoothing scale `H = β^w`. -/
theorem cquad_pos_fixed (q : CQuadData) (h : q.σ = 1) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (k : ℕ) (hcaseP : PisotCharacterBound q.β 1 P S (max k P.natDegree)) :
    ∃ (c₂ CP cH Km c0 : ℝ) (A EM ET n0 wmin : ℕ), 0 < c₂ ∧ 0 ≤ CP ∧ 0 < cH ∧ 0 < Km ∧
      0 < c0 ∧ c0 ≤ 1 / 8 ∧ 1 ≤ ET ∧ 1 ≤ wmin ∧
      ∀ w : ℕ, wmin ≤ w → ∀ X : ℝ, 2 ≤ X → (q.β ^ w) ^ ET ≤ X ^ (1 / 8 : ℝ) →
        ∀ (weight : Targets.ArithmeticWeight) (cut : Targets.ProgressionCut),
          1 ≤ cut.lower → cut.upper ≤ X →
          ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k → ∀ j₀ ∈ S,
            ‖∑ n ∈ cut.indices ⌊X⌋₊, (weight.value n : ℂ) *
                eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (cquadS q.β (intEval P (n + j) + b j) : ℝ))‖ ≤
              cH * ((q.β ^ w) ^ (6 * 1))⁻¹ * (X * (1 + Real.log (2 * X))) +
              (q.β ^ w) ^ EM * (4 * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A) +
                CP * X * Real.log (2 * X) ^ 6 *
                  X ^ (-(c₂ * distZ ((resonanceD q.β : ℝ) * (2 * θ j₀)) ^ 2))) +
              2 * ((1 + Real.log (2 * X)) * n0) := by
  have hβ : 1 < q.β := q.one_lt
  have hb0 := q.beta_pos
  have hd : 2 ≤ dimP q.β := two_le_dimP q.nonint
  set s := P.natDegree with hsdef
  obtain ⟨hL, hL5⟩ := q.Lq_facts h
  set L := q.Lq with hLdef
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  choose Qf hQdeg hQev hQid using fun j => cterm_shift_coeffs P hPint j
  set Amax : ℝ := ∑ j ∈ S, ∑ l ∈ range s, |(((Qf j).coeff (l + 1) : ℤ) : ℝ)| with hAmax
  have hAmax0 : 0 ≤ Amax := by positivity
  set Bx := q.slotBox (1 + Amax) with hBx
  set Npc : ℕ := S.card * (Bx.card * (q.A + 7)) with hNpc
  obtain ⟨n0, hn0⟩ := crank_eventually_nonneg hP1 hlead
  obtain ⟨c₂, hc₂, CP, hCP, hcase⟩ := hcaseP
  obtain ⟨Km, c0, cH, A, EM, ET, hKm, hc0, hc08, hcH, hET1, hmodes⟩ :=
    crank_modes_global (β := q.β) s hP1 hd 1 le_rfl
  set T : ℕ := s.factorial * L with hT
  have hT0 : 0 < T := Nat.mul_pos (Nat.factorial_pos _) hL0
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt (max 2 (max (T : ℝ) (Npc : ℝ))) hβ
  refine ⟨c₂, CP, cH, Km, c0, A, EM, ET, n0, max w₂ 1, hc₂, hCP, hcH, hKm, hc0, hc08, hET1,
    le_max_right _ _, ?_⟩
  intro w hw X hX hHET weight cut hlow hup b θ Q hQ j₀ hj₀
  set H : ℝ := q.β ^ w with hHdef
  have hHge : max 2 (max (T : ℝ) (Npc : ℝ)) ≤ H :=
    hw₂.le.trans (pow_le_pow_right₀ hβ.le (le_of_max_le_left hw))
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hHge
  have hTH : (T : ℝ) ≤ H ^ 1 := by
    rw [pow_one]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hHge
  have hNH : (Npc : ℝ) ≤ H ^ 1 := by
    rw [pow_one]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans hHge
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set N := ⌊X⌋₊ with hN
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  set I := cut.indices N with hI
  have hIsub : I ⊆ Icc 1 N := by
    rw [hI]; unfold Targets.ProgressionCut.indices; exact filter_subset _ _
  -- the readings on the classes
  have hp0 : 0 < dimP q.β - 1 := by omega
  set p₀ : Fin (dimP q.β - 1) := ⟨0, hp0⟩ with hp₀
  set cf : ℕ → Fin s → ℝ := fun j l => (((Qf j).coeff ((l : ℕ) + 1) : ℤ) : ℝ) with hcf
  set Av : ℕ → Fin s × Fin (dimP q.β - 1) → ℝ := fun j lp =>
    if lp.2 = p₀ then cf j lp.1 else 0 with hAv
  set ζ0 : ℕ → ℝ := fun j => Int.fract (((intEval P j + b j : ℤ) : ℝ) * q.β / L) with hζ0
  set ρf : ℕ → ℕ → ℝ := fun u j => (((intEval P (u + j) + b j) % (L : ℤ) : ℤ) : ℝ) with hρf
  set f : ℕ → (Fin s × Fin (dimP q.β - 1) → ℝ) → ℂ := fun u t =>
    ∏ j ∈ S, q.classRead Bx (θ j) (ρf u j) (ζ0 j) (Av j) t with hf
  have hf1 : ∀ u t, ‖f u t‖ ≤ 1 := fun u t =>
    crank_prod_norm_le S _ (fun j t => (q.classRead_norm _ _ _ _ _ t).le) t
  have hpiece : ∀ u < T, CTermPiecewise (f u) (H ^ 1) := by
    intro u _
    refine crank_piecewise_mono (crank_piecewise_prod S _ _ fun j _ =>
      q.classRead_piecewise h Bx (θ j) (ρf u j) (ζ0 j) (Av j)) ?_
    refine le_trans (le_of_eq ?_) hNH
    rw [hNpc]; push_cast; ring
  -- the twisted weight: the case-(P) character with frequencies `2θ_j`
  set ψ : ℕ → ℝ := fun n => ∑ j ∈ S, 2 * θ j *
    (pisotScore q.β 1 (intEval P (n + j) + b j) : ℝ) with hψ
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
    X ^ (-(c₂ * distZ ((resonanceD q.β : ℝ) * (2 * θ j₀)) ^ 2)) with hM₁def
  have hM₁ : ∀ u < T, ∀ kk : Fin s × Fin (dimP q.β - 1) → ℤ,
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % T = u),
        W n * ePhase (dotR kk (cTermParam q.β s T n))‖ ≤ M₁ := fun u hu kk =>
    crank_class_twist s hP1 k N I hIsub weight.value ψ Q hQ M₁
      (fun Q' hQ' => hcase X hX weight cut hlow hup b (fun j => 2 * θ j) Q' hQ' j₀ hj₀)
      T hT0 u hu kk
  have hsmooth := hmodes X H T hX hH2 hT0 hTH hHET f hf1 hpiece weight 1 N hNX W hW M₁ hM₁
  -- the summand on nonnegative inputs
  set Bad := I.filter fun n => n < n0 with hBad
  set act : ℕ → ℂ := fun n => (weight.value n : ℂ) *
    eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (cquadS q.β (intEval P (n + j) + b j) : ℝ)) with hact
  have ha : ∀ n ∈ I, n ∉ Bad → act n = (weight.value n : ℂ) * eR (Q.eval (n : ℝ) + ψ n) *
      f (n % T) (cTermParam q.β s T n) := by
    intro n hnI hnB
    have hn0n : n0 ≤ n := by
      by_contra hc; exact hnB (mem_filter.2 ⟨hnI, by omega⟩)
    set t := cTermParam q.β s T n with ht
    set u := n % T with hu
    have hcube := cterm_param_mem_cube (β := q.β) s T n
    -- the digit `e_0` of every input is its reading
    have hread : ∀ j ∈ S, ∃ vN : ℕ, ((vN : ℕ) : ℤ) = intEval P (n + j) + b j ∧
        cquadS q.β (intEval P (n + j) + b j) =
          2 * (pisotScore q.β 1 (intEval P (n + j) + b j) : ℤ) -
            (q.slotRead Bx (ρf u j) (ζ0 j + ∑ k, Av j k * t k) : ℤ) := by
      intro j hj
      have hv0 : 0 ≤ intEval P (n + j) + b j := by
        have := hn0 (n + j) (by omega); positivity
      set vN := (intEval P (n + j) + b j).toNat with hvN
      have hvNz : ((vN : ℕ) : ℤ) = intEval P (n + j) + b j := Int.toNat_of_nonneg hv0
      refine ⟨vN, hvNz, ?_⟩
      rw [← hvNz, q.cquad_S_eq h vN]
      have hZ : cquadZ q.β (vN : ℤ) = (pisotScore q.β 1 (vN : ℤ) : ℤ) := by
        rw [cquadZ_eq_pisotScore]
      rw [hZ]
      congr 1
      -- `ζ ≡ vβ/L (mod 1)`
      obtain ⟨Nz, hNz⟩ := cquad_zeta_cong q.β P hPint j (b j) (Qf j) (hQid j) L hL0 n
      have hsumA : ∑ k, Av j k * t k = ∑ l : Fin s, cf j l * t (l, p₀) := cq_sum_Av p₀ (cf j) t
      have ht' : ∀ l : Fin s, t (l, p₀) = Int.fract (q.β ^ (0 + 1) * (n : ℝ) ^ ((l : ℕ) + 1) /
          ((s.factorial * L : ℕ) : ℝ)) := fun l => rfl
      have hζ : ζ0 j + ∑ k, Av j k * t k = (vN : ℝ) * q.β / L + ((-Nz : ℤ) : ℝ) := by
        rw [hsumA]
        simp only [ht']
        have hvr : ((vN : ℕ) : ℝ) = ((intEval P (n + j) + b j : ℤ) : ℝ) := by exact_mod_cast hvNz
        rw [hvr, hNz, hζ0]; push_cast; ring
      -- `ρ ≡ v (mod L)`
      have hmod := cterm_intEval_modEq P hPint j L (n := n) (u := u) (Nat.mod_modEq n T).symm
      obtain ⟨dq, hdq⟩ := hmod
      have hρ : ρf u j = (vN : ℝ) + (L : ℝ) * ((-dq - (intEval P (u + j) + b j) / (L : ℤ) : ℤ) : ℝ) := by
        simp only [hρf]
        have e := Int.emod_def (intEval P (u + j) + b j) (L : ℤ)
        have hvr : ((vN : ℕ) : ℤ) = intEval P (u + j) + b j + L * dq := by rw [hvNz]; linarith
        have : (intEval P (u + j) + b j) % (L : ℤ) =
            (vN : ℤ) + L * (-dq - (intEval P (u + j) + b j) / (L : ℤ)) := by
          rw [e, hvr]; ring
        rw [this]; push_cast; ring
      -- the box
      have hζb : |ζ0 j + ∑ k, Av j k * t k| ≤ 1 + Amax := by
        rw [hsumA]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
        · refine (abs_sum_le_sum_abs _ _).trans ?_
          have hl : ∀ l : Fin s, |cf j l * t (l, p₀)| ≤ |cf j l| := by
            intro l
            rw [abs_mul]
            have h1 := hcube (l, p₀) (Set.mem_univ _)
            rw [Set.mem_Ico] at h1
            have : |t (l, p₀)| ≤ 1 := by rw [abs_of_nonneg h1.1]; exact h1.2.le
            exact (mul_le_of_le_one_right (abs_nonneg _) this)
          refine (sum_le_sum fun l _ => hl l).trans ?_
          have e1 : ∑ l : Fin s, |cf j l| = ∑ l ∈ range s, |(((Qf j).coeff (l + 1) : ℤ) : ℝ)| :=
            Fin.sum_univ_eq_sum_range (fun l => |(((Qf j).coeff (l + 1) : ℤ) : ℝ)|) s
          rw [e1, hAmax]
          exact single_le_sum (f := fun j => ∑ l ∈ range s, |(((Qf j).coeff (l + 1) : ℤ) : ℝ)|)
            (fun _ _ => by positivity) hj
      have hρ0 : 0 ≤ ρf u j := by
        simp only [hρf]; exact_mod_cast Int.emod_nonneg _ (by omega)
      have hρL : ρf u j ≤ L := by
        simp only [hρf]
        have := Int.emod_lt_of_pos (intEval P (u + j) + b j) (show (0 : ℤ) < L by omega)
        exact_mod_cast this.le
      have hsl := q.slotRead_eq h Bx vN (ζ0 j + ∑ k, Av j k * t k) (ρf u j) (-Nz) _ hζ hρ
        (fun p hp => q.slotRead_box h hζb hρ0 hρL p hp)
      rw [hsl]
    simp only [hact, hf, mul_assoc]
    congr 1
    have hsum : Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (cquadS q.β (intEval P (n + j) + b j) : ℝ) =
        (Q.eval (n : ℝ) + ψ n) + ∑ j ∈ S,
          -(θ j * (q.slotRead Bx (ρf u j) (ζ0 j + ∑ k, Av j k * t k) : ℝ)) := by
      simp only [hψ]
      rw [add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨vN, -, hS⟩ := hread j hj
      rw [hS]; push_cast; ring
    rw [hsum, crank_eR_add, crank_eR_sum]
    rfl
  have ha1 : ∀ n, ‖act n‖ ≤ |weight.value n| := by
    intro n
    simp only [hact]
    rw [norm_mul, cchar_norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsplit := crank_sum_split N T hT0 I hIsub weight.value (fun n => Q.eval (n : ℝ) + ψ n)
    act f hf1 (cTermParam q.β s T) Bad ha ha1
  -- the initially negative inputs
  have hBadw : ∑ n ∈ I.filter (fun n => n ∈ Bad), |weight.value n| ≤
      (1 + Real.log (2 * X)) * n0 := by
    have hfilt : I.filter (fun n => n ∈ Bad) = Bad := by
      ext n
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
    rw [hfilt]
    have hcard : (Bad.card : ℝ) ≤ n0 := by
      have : Bad ⊆ range n0 := fun n hn => mem_range.2 (mem_filter.1 hn).2
      have := card_le_card this
      rw [card_range] at this
      exact_mod_cast this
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
      _ ≤ n0 * (1 + Real.log (2 * X)) := mul_le_mul_of_nonneg_right hcard hlog
      _ = _ := by ring
  have hmaj := cterm_maj_sum_log hX1 weight 1 N le_rfl hNX
  have hcoef : 0 ≤ cH * (H ^ (6 * 1))⁻¹ := by positivity
  have hfin := mul_le_mul_of_nonneg_left hmaj hcoef
  calc ‖∑ n ∈ I, act n‖ ≤ _ := hsplit
    _ ≤ (cH * (H ^ (6 * 1))⁻¹ * ∑ n ∈ Icc 1 N, (cTermMaj weight).value n +
          H ^ EM * (4 * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A) + M₁)) +
        2 * ((1 + Real.log (2 * X)) * n0) := add_le_add hsmooth (by linarith [hBadw])
    _ ≤ _ := by linarith

end GelfondSarnak.PisotNumeration
