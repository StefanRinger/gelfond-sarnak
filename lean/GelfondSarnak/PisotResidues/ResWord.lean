import GelfondSarnak.PisotResidues.RankCriterion
import GelfondSarnak.PisotNumeration.CNegUFinal
import GelfondSarnak.PisotNumeration.CQLowMain
import GelfondSarnak.MainTheorems.SmallCoefficients

/-!
# The residue-word laws (c:preperiod-residue)

Paper, Corollary `c:preperiod-residue` ("The exact residual obstruction"), the count formula:
for a score `z` with a character bound of the form of Theorem `c:pisot-character`
(`CCharScoreBound z D P S 0`), every fixed word of residues modulo `m` has count
`(g₀/m)^{|S|} #{n : z(P(n+j)+b_j) ≡ a_j (mod g₀) (j ∈ S)} + O_m(X^{1−c_m})`, `g₀ = (m, D)`
(`rw_of_char`). Proof as in the paper: "Expand the indicators modulo `m`. A row `k` is
resonant precisely when `m ∣ Dk_j` for every `j`, equivalently `(m/g₀) ∣ k_j`; these rows give
the indicator modulo `g₀`. Every other row has `‖Dk_{j₀}/m‖ ≥ 1/m`" and is bounded by the
character estimate.

Applications: case (P) (`masterCRowOne_holds`), case (B) (`caseB_holds`), the rank score
(`rankCharacter_holds`, c:rank-character, last sentence) and the quadratic scores
(`quadraticCharacter_holds`, c:quadratic-character, end of proof).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

/-- The product of `|S|` Fourier sums over one frequency set `T`. -/
theorem rw_prod_fourier (S : Finset ℕ) (m : ℕ) (T : Finset ℕ) (t : ℕ → ℤ) :
    ∏ j ∈ S, ((m : ℂ)⁻¹ * ∑ k ∈ T, eR ((k : ℝ) * (t j : ℝ) / m)) =
      (m : ℂ)⁻¹ ^ S.card * ∑ κ ∈ Fintype.piFinset (fun _ : S => T),
        eR (∑ j : S, (κ j : ℝ) * (t j : ℝ) / m) := by
  rw [← Finset.prod_coe_sort S, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Finset.prod_univ_sum]
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [crank_eR_sum]

open Classical in
/-- The pointwise Fourier identity: the indicator word modulo `m` minus `(g₀/m)^{|S|}` times
the indicator word modulo `g₀` is the sum over the nonresonant rows. -/
theorem rw_pointwise (S : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) (D : ℕ) (y a : ℕ → ℤ) :
    ∏ j ∈ S, (((if y j ≡ a j [ZMOD m] then (1 : ℝ) else 0) : ℝ) : ℂ) -
      ((Nat.gcd m D : ℂ) / m) ^ S.card *
        ∏ j ∈ S, (((if y j ≡ a j [ZMOD (Nat.gcd m D)] then (1 : ℝ) else 0) : ℝ) : ℂ) =
      (m : ℂ)⁻¹ ^ S.card * ∑ κ ∈ Fintype.piFinset (fun _ : S => range m) \
          Fintype.piFinset (fun _ : S => costrRes m D),
        eR (∑ j : S, (κ j : ℝ) * ((y j - a j : ℤ) : ℝ) / m) := by
  set g := Nat.gcd m D with hg
  have h1 : ∏ j ∈ S, (((if y j ≡ a j [ZMOD m] then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ∏ j ∈ S, ((m : ℂ)⁻¹ * ∑ k ∈ range m, eR ((k : ℝ) * ((y j - a j : ℤ) : ℝ) / m)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← costr_ind_fourier hm]
    unfold costrInd
    by_cases h : y j ≡ a j [ZMOD (m : ℤ)] <;> simp [h]
  have h2 : ((g : ℂ) / m) ^ S.card *
        ∏ j ∈ S, (((if y j ≡ a j [ZMOD g] then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ∏ j ∈ S, ((m : ℂ)⁻¹ * ∑ k ∈ costrRes m D,
        eR ((k : ℝ) * ((y j - a j : ℤ) : ℝ) / m)) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [costr_res_sum hm, ← hg]
    congr 1
    have hiff : y j ≡ a j [ZMOD (g : ℤ)] ↔ (g : ℤ) ∣ y j - a j :=
      Int.modEq_iff_dvd.trans dvd_sub_comm
    by_cases h : y j ≡ a j [ZMOD (g : ℤ)]
    · simp [h, hiff.1 h]
    · have h' : ¬ (g : ℤ) ∣ y j - a j := fun h' => h (hiff.2 h')
      simp [h, h']
  have hsub : Fintype.piFinset (fun _ : S => costrRes m D) ⊆
      Fintype.piFinset (fun _ : S => range m) :=
    Fintype.piFinset_subset _ _ fun _ => Finset.filter_subset _ _
  rw [h1, h2, rw_prod_fourier, rw_prod_fourier, ← mul_sub, ← Finset.sum_sdiff hsub]
  ring

/-- Paper: c:preperiod-residue, the count formula, from a character bound of the form of
Theorem `c:pisot-character` (`k = 0`). -/
theorem rw_of_char {z : ℤ → ℤ} {D : ℕ} {P : Polynomial ℚ} {S : Finset ℕ}
    (h : CCharScoreBound z D P S 0) : ResidueWordLaw z D P S := by
  classical
  intro m hm
  obtain ⟨c₂, hc₂, C, hC, hb⟩ := h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set e : ℝ := c₂ / (m : ℝ) ^ 2 with he
  have he0 : 0 < e := by positivity
  obtain ⟨CA, hCA0, hCA⟩ := cterm_log_pow_bound 6 (b := min (e / 2) 1) (lt_min (by positivity)
    one_pos) (min_le_right _ _)
  set cm : ℝ := min (e / 2) 1 with hcm
  have hcm0 : 0 < cm := lt_min (by positivity) one_pos
  have hcme : cm ≤ e / 2 := min_le_left _ _
  refine ⟨cm, C * CA, hcm0, fun X hX wt cut hlo hup b a => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set I := cut.indices ⌊X⌋₊ with hI
  set g := Nat.gcd m D with hg
  set Kset := Fintype.piFinset (fun _ : S => range m) \
    Fintype.piFinset (fun _ : S => costrRes m D) with hK
  -- the difference as a sum over the nonresonant rows
  have hdiff : ((resWordSum z P S b m a wt I -
      ((g : ℝ) / m) ^ S.card * resWordSum z P S b g a wt I : ℝ) : ℂ) =
      (m : ℂ)⁻¹ ^ S.card * ∑ κ ∈ Kset, ∑ n ∈ I, (wt.value n : ℂ) *
        eR (∑ j : S, (κ j : ℝ) * ((z (intEval P (n + j) + b j) - a j : ℤ) : ℝ) / m) := by
    unfold resWordSum
    have hL : ((∑ n ∈ I, wt.value n * ∏ j ∈ S,
          (if z (intEval P (n + j) + b j) ≡ a j [ZMOD m] then (1 : ℝ) else 0) -
        ((g : ℝ) / m) ^ S.card * ∑ n ∈ I, wt.value n * ∏ j ∈ S,
          (if z (intEval P (n + j) + b j) ≡ a j [ZMOD g] then (1 : ℝ) else 0) : ℝ) : ℂ) =
        ∑ n ∈ I, (wt.value n : ℂ) * (∏ j ∈ S,
          (((if z (intEval P (n + j) + b j) ≡ a j [ZMOD m] then (1 : ℝ) else 0) : ℝ) : ℂ) -
          ((g : ℂ) / m) ^ S.card * ∏ j ∈ S,
          (((if z (intEval P (n + j) + b j) ≡ a j [ZMOD g] then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod,
        Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      ring
    rw [hL, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hp := rw_pointwise S hm D (fun j => z (intEval P (n + j) + b j)) a
    beta_reduce at hp
    rw [hp, ← Finset.mul_sum]
    ring
  -- every nonresonant row is bounded by the character estimate
  have hrow : ∀ κ ∈ Kset, ‖∑ n ∈ I, (wt.value n : ℂ) *
      eR (∑ j : S, (κ j : ℝ) * ((z (intEval P (n + j) + b j) - a j : ℤ) : ℝ) / m)‖ ≤
        C * CA * X ^ (1 - cm) := by
    intro κ hκ
    rw [hK, Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hκ
    obtain ⟨hκ1, hκ2⟩ := hκ
    push Not at hκ2
    obtain ⟨j₀, hj₀⟩ := hκ2
    have hnr : ¬ (m : ℤ) ∣ (D : ℤ) * (κ j₀ : ℕ) := fun h' =>
      hj₀ (mem_filter.2 ⟨hκ1 j₀, h'⟩)
    set θ : ℕ → ℝ := fun j => if hj : j ∈ S then (κ ⟨j, hj⟩ : ℝ) / m else 0 with hθ
    have hθj : ∀ j : S, θ j = (κ j : ℝ) / m := fun j => by
      simp only [hθ, dite_eq_left_of_eq_true (eq_true j.2)]
    have e1 : ∑ n ∈ I, (wt.value n : ℂ) *
        eR (∑ j : S, (κ j : ℝ) * ((z (intEval P (n + j) + b j) - a j : ℤ) : ℝ) / m) =
        eR (-(∑ j : S, (κ j : ℝ) * (a j : ℝ) / m)) * ∑ n ∈ I, (wt.value n : ℂ) *
          eR ((0 : Polynomial ℝ).eval (n : ℝ) + ∑ j ∈ S, θ j * (z (intEval P (n + j) + b j) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← ts_eR_add]
      congr 2
      rw [Polynomial.eval_zero, zero_add, ← Finset.sum_coe_sort S, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hθj j]
      push_cast
      ring
    rw [e1, norm_mul, cchar_norm_eR, one_mul]
    have hbd := hb X hX wt cut hlo hup b θ 0 (by rw [Polynomial.natDegree_zero]) j₀ j₀.2
    refine hbd.trans ?_
    have hdist : 1 / (m : ℝ) ≤ distZ ((D : ℝ) * θ j₀) := by
      rw [hθj j₀]
      exact costr_nonres_dist hm hnr
    have hdist2 : e ≤ c₂ * distZ ((D : ℝ) * θ j₀) ^ 2 := by
      have h1 : (1 / (m : ℝ)) ^ 2 ≤ distZ ((D : ℝ) * θ j₀) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdist 2
      rw [he, div_eq_mul_one_div, show (1 : ℝ) / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h1 hc₂.le
    have hpow : X ^ (-(c₂ * distZ ((D : ℝ) * θ j₀) ^ 2)) ≤ X ^ (-e) :=
      crank_rpow_anti hX1 hdist2
    have hlog := hCA X hX
    have hL6 : Real.log (2 * X) ^ 6 ≤ (1 + Real.log (2 * X)) ^ 6 := by
      have h0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      exact pow_le_pow_left₀ h0 (by linarith) 6
    calc C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * distZ ((D : ℝ) * θ j₀) ^ 2)) ≤
        C * X * (CA * X ^ cm) * X ^ (-e) := by
          gcongr
          exact hL6.trans hlog
      _ = C * CA * (X * (X ^ cm * X ^ (-e))) := by ring
      _ ≤ C * CA * X ^ (1 - cm) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e2 : X * (X ^ cm * X ^ (-e)) = X ^ (1 + cm + -e) := by
            rw [Real.rpow_add hX0 (1 + cm) (-e), Real.rpow_add hX0 1 cm, Real.rpow_one]; ring
          rw [e2]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- summing the rows
  have hcard : (Kset.card : ℝ) ≤ (m : ℝ) ^ S.card := by
    have : Kset.card ≤ m ^ S.card := by
      calc Kset.card ≤ (Fintype.piFinset (fun _ : S => range m)).card :=
            card_le_card sdiff_subset
        _ = m ^ S.card := by
            rw [Fintype.card_piFinset, Finset.prod_const, card_range, Finset.card_univ,
              Fintype.card_coe]
    exact_mod_cast this
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_pow, norm_inv,
    Complex.norm_natCast]
  have hpos : 0 ≤ C * CA * X ^ (1 - cm) := by positivity
  calc ((m : ℝ)⁻¹) ^ S.card * ‖∑ κ ∈ Kset, _‖ ≤
      ((m : ℝ)⁻¹) ^ S.card * ∑ _κ ∈ Kset, C * CA * X ^ (1 - cm) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hrow))
          (by positivity)
    _ = ((m : ℝ)⁻¹) ^ S.card * (Kset.card * (C * CA * X ^ (1 - cm))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ)⁻¹) ^ S.card * ((m : ℝ) ^ S.card * (C * CA * X ^ (1 - cm))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpos) (by positivity)
    _ = C * CA * X ^ (1 - cm) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hmR.ne', one_pow, one_mul]

/-! ### Applications -/

/-- Paper: c:preperiod-residue, case (P). -/
theorem rw_caseP (R : PisotRowData) :
    ResidueWordLaw (fun v => (pisotScore R.β R.c v : ℤ)) (resonanceD R.β) R.P R.S :=
  rw_of_char ((cchar_pisotCharacterBound_iff R.β R.c R.P R.S 0).1
    (masterCRowOne_holds Barge.weakFiniteness_holds R 0))

/-- Paper: c:preperiod-residue, case (B). -/
theorem rw_caseB (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β)
    (h3 : 3 ≤ dimP β ∨ 1 < calgNβ β) (lam : ℝ → ℤ) (hlam : lam 0 = 0)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hlin : P.natDegree = 1 → S.card = 1) :
    ResidueWordLaw (ccharPreperiodScore β lam) (resonanceD β) P S :=
  rw_of_char (caseB_holds Barge.weakFiniteness_holds MainTheorems.cSmallCoefficientsStatement_holds
    β hP hβZ h3 lam hlam P hPint hP1 hlead S hS hlin 0)

/-- Paper: c:rank-character, last sentence ("its residue-word law is the formula of
Corollary c:preperiod-residue"). -/
theorem crankResidueWord_holds : CRankResidueWordStatement := by
  intro β _ hP hβZ mu hmu bstar c hc htr P hPint hP1 hlead S hS hlin
  exact rw_of_char (rankCharacter_holds Barge.weakFiniteness_holds β hP hβZ mu hmu bstar c hc
    htr P hPint hP1 hlead S hS hlin 0)

/-- Paper: c:quadratic-character, final paragraph of the proof (the count formula for the
quadratic scores). -/
theorem cquadResidueWord_holds : CQuadResidueWordStatement := by
  intro q F P hPint hP1 hlead S hS hlin
  exact rw_of_char (quadraticCharacter_holds Barge.weakFiniteness_holds q F P hPint hP1 hlead
    S hS hlin 0)

end GelfondSarnak.PisotResidues
