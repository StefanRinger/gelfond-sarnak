import GelfondSarnak.Morphic.OAIMainTerm
import GelfondSarnak.Morphic.OAIListClass
import GelfondSarnak.Morphic.OAIPrivTests
import GelfondSarnak.Morphic.OAIDensity

/-!
# Completion of the proof of OAI Theorem 13.3 (High trace)

OAI, Section 16, "Completion of the proof of Theorem 13.3. The density assertion is Lemma 13.4.
Apply Proposition 14.1 to split the trace sum into retained and discarded configurations. For the
retained part, the triangle inequality bounds the absolute full expectation by
`E_F R_d |E_{S∖F} K_d ∏_j 1_Y(n + b_j)|`. Now apply Proposition 15.3. Their discarded
contributions are `O(exp(−B^{1+ε/2}))`. The retained conditional main term is bounded by
Lemma 16.6. Since `ℓ = 2⌊B⌋`, `B^{−(1+2c_*)ℓ} + O(exp(−B^{1+ε/2})) ≤ B^{−(1+c_*)ℓ}` for
sufficiently large `B`. This proves the trace assertion and completes the theorem."

Lean form: `oaiHighTrace_of_mainTerm : OAIMainTermBound → OAIHighTrace`, i.e. Lemma 16.6
(`OAIMainTermBound`, the retained conditional main term) implies Theorem 13.3 in the form used in
Section 17 (`OAIHighTrace`). The set is `Y = oaiY B h D` (Definition 13.1), periodic by
`oaiY_periodic`, with the density bound of Lemma 13.4 (`oaiY_density`). For one line:

* `trace_line_bound`: the split `1 = R_d + (1 − R_d)` (Proposition 14.1), the conditional
  triangle inequality `abs_avgΩ_mul_le` (`R_d` depends only on the fixed residues,
  `retained_congr`), and the pointwise reduction of Proposition 15.3 (`sieve_lists_pointwise`) at
  every retained assignment of the fixed coordinates: the low lists give the retained
  conditional main term `oaiSieveCoef(M) ∑_L mainLL`, the error lists give
  `sieveErr(M) ∑_L E[K⁺ I_L]` ("we may drop the retained-data restriction in this positive
  bound");
* `trace_err_le_cls`: an error list contributes only if its specifications qualify jointly, and
  then it belongs to the class `ErrCls` of Lemma 15.2 ("joint qualification ... is inconsistent
  and contributes zero").

Summing over lines, the discarded configurations give `4 exp(−B^{1+ε/2})` (14.2,
`retained_complement_small`), the error lists give `exp(−B^{1+ε/2})` (Lemma 13.7 with the tests of
Lemma 15.2: `list_class_small`, `priv_class_data`, using `sieveErr(M) ≤ e^B`,
`trace_sieveErr_le`), and the main term gives `B^{−(1+2c_*)ℓ}` (`OAIMainTermBound`). The final
numerics are `trace_final_numerics`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-! ### Numerics -/

/-- `2^M (2^M M!) ≤ e^B` as soon as `4 M log B ≤ B` and `log B ≥ 1`. -/
theorem sieveErr_le_exp_of {B : ℝ} {M : ℕ} (hB : 0 < B) (hL : 1 ≤ Real.log B)
    (h4 : 4 * (M : ℝ) * Real.log B ≤ B) : sieveErr M ≤ Real.exp B := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hfac : (M.factorial : ℝ) ≤ (M : ℝ) ^ M := by exact_mod_cast Nat.factorial_le_pow M
  have h1 : sieveErr M ≤ (4 * (M : ℝ)) ^ M := by
    unfold sieveErr
    have h2 : (0 : ℝ) ≤ 2 ^ M := by positivity
    calc (2 : ℝ) ^ M * (2 ^ M * (M.factorial : ℝ)) ≤ 2 ^ M * (2 ^ M * (M : ℝ) ^ M) := by
          gcongr
      _ = (2 * 2 * (M : ℝ)) ^ M := by rw [mul_pow, mul_pow]; ring
      _ = (4 * (M : ℝ)) ^ M := by norm_num
  have h4M : 4 * (M : ℝ) ≤ B := by nlinarith
  have h2 : (4 * (M : ℝ)) ^ M ≤ B ^ M := pow_le_pow_left₀ (by positivity) h4M M
  have h3 : B ^ M = Real.exp (M * Real.log B) := by
    rw [Real.exp_nat_mul, Real.exp_log hB]
  have h5 : (M : ℝ) * Real.log B ≤ B := by nlinarith
  calc sieveErr M ≤ B ^ M := h1.trans h2
    _ = Real.exp (M * Real.log B) := h3
    _ ≤ Real.exp B := Real.exp_le_exp.2 h5

/-- The truncation constant of Proposition 15.3 is at most `e^B`: with
`M = t₀(LJ + 1) ≪ B^{4ε + 1 − ρ} log B`, `2^M (2^M M!) ≤ (4M)^M ≤ exp(M log B) ≤ e^B`. -/
theorem trace_sieveErr_le (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    sieveErr (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) ≤ Real.exp B := by
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have hr : (0 : ℝ) < 1 - 4 * oaiEps - (1 - oaiRho) - 2 * (1 / 100) := by
    unfold oaiEps oaiRho; norm_num
  filter_upwards [(isLittleO_log_rpow_atTop hδ).def (by norm_num : (0 : ℝ) < 1),
    (tendsto_rpow_atTop hr).eventually_ge_atTop (24 * C₀), eventually_ge_atTop (Real.exp 1)]
    with B hlog hrB hBe
  have hB1 : 1 ≤ B := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hBe
  have hB0 : 0 < B := by linarith
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hB0.le _),
    one_mul] at hlog
  have hlog' : Real.log B ≤ B ^ (1 / 100 : ℝ) := by linarith [le_abs_self (Real.log B)]
  refine sieveErr_le_exp_of hB0 hL1 ?_
  set a := B ^ (4 * oaiEps) with ha
  set c := B ^ (1 - oaiRho) with hc
  set d := B ^ (1 / 100 : ℝ) with hd
  set r := B ^ (1 - 4 * oaiEps - (1 - oaiRho) - 2 * (1 / 100)) with hrdef
  have hprod : a * c * d * d * r = B := by
    rw [ha, hc, hd, hrdef, ← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0,
      ← Real.rpow_add hB0]
    conv_rhs => rw [← Real.rpow_one B]
    congr 1; ring
  have ha1 : 1 ≤ a := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hc1 : 1 ≤ c := Real.one_le_rpow hB1 (by unfold oaiRho; norm_num)
  have ht : (oaiT0 B : ℝ) ≤ 2 * a := by
    have : (oaiT0 B : ℝ) < a + 1 := by
      unfold oaiT0; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)
    linarith
  have hLs : (oaiSpecLen B : ℝ) ≤ c := Nat.floor_le (Real.rpow_nonneg hB0.le _)
  have hJ : (oaiJ C₀ B : ℝ) ≤ C₀ * Real.log B + 1 := oaiJ_le (by linarith) hB1
  have hCL : 1 ≤ C₀ * Real.log B := by nlinarith
  have hL0 : 0 ≤ Real.log B := by linarith
  push_cast
  calc 4 * ((oaiT0 B : ℝ) * ((oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) + 1)) * Real.log B
      ≤ 4 * (2 * a * (c * (C₀ * Real.log B + 1) + 1)) * Real.log B := by gcongr
    _ ≤ 4 * (2 * a * (c * (3 * (C₀ * Real.log B)))) * Real.log B := by
        gcongr
        nlinarith
    _ = 24 * C₀ * (a * c * Real.log B * Real.log B) := by ring
    _ ≤ r * (a * c * d * d) := by
        gcongr
    _ = B := by rw [← hprod]; ring

/-- The final numerics: `B^{−(1+2c_*)ℓ} + 4 e^{−B^{1+ε/2}} + e^{−B^{1+ε/2}} ≤ B^{−(1+c_*)ℓ}` for
large `B`, since `ℓ = 2⌊B⌋`. -/
theorem trace_final_numerics : ∀ᶠ B : ℝ in atTop,
    B ^ (-(1 + 2 * oaiCstar) * (oaiEll B : ℝ)) + 4 * Real.exp (-B ^ (1 + oaiEps / 2)) +
      Real.exp (-B ^ (1 + oaiEps / 2)) ≤ B ^ (-(1 + oaiCstar) * (oaiEll B : ℝ)) := by
  have hε : (0 : ℝ) < oaiEps / 2 := by unfold oaiEps; norm_num
  filter_upwards [(isLittleO_log_rpow_atTop hε).def (by norm_num : (0 : ℝ) < 1 / 8),
    eventually_ge_atTop (10 ^ 6 : ℝ)] with B hlog hB6
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hB0.le _)] at hlog
  have hlog' : Real.log B ≤ 1 / 8 * B ^ (oaiEps / 2) := by
    linarith [le_abs_self (Real.log B)]
  have hlog0 : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hfl1 : B - 1 ≤ (⌊B⌋₊ : ℝ) := by have := Nat.lt_floor_add_one B; linarith
  have hfl2 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB0.le
  set ℓ : ℝ := (oaiEll B : ℝ) with hℓ
  have hℓdef : ℓ = 2 * (⌊B⌋₊ : ℝ) := by simp [hℓ, oaiEll]
  have hℓlo : B ≤ ℓ := by rw [hℓdef]; linarith
  have hℓhi : ℓ ≤ 2 * B := by rw [hℓdef]; linarith
  have hc : oaiCstar = 1 / 1000000 := by unfold oaiCstar oaiEps; norm_num
  set X := B ^ (-(1 + oaiCstar) * ℓ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hB0 _
  have hsplit : B ^ (-(1 + 2 * oaiCstar) * ℓ) = X * B ^ (-(oaiCstar * ℓ)) := by
    rw [hX, ← Real.rpow_add hB0]; congr 1; ring
  have hcl : 1 ≤ oaiCstar * ℓ := by rw [hc]; nlinarith
  have hbig : B ≤ B ^ (oaiCstar * ℓ) := by
    have := Real.rpow_le_rpow_of_exponent_le hB1 hcl
    rwa [Real.rpow_one] at this
  have hhalf : B ^ (-(oaiCstar * ℓ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hB0.le]
    have h2 : (2 : ℝ) ≤ B ^ (oaiCstar * ℓ) := by linarith
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  set Y := B ^ (1 + oaiEps / 2) with hY
  have hYB : Y = B * B ^ (oaiEps / 2) := by rw [hY, Real.rpow_add hB0, Real.rpow_one]
  have hBe : 1 ≤ B ^ (oaiEps / 2) := Real.one_le_rpow hB1 hε.le
  have hexp_ineq : 9 + (1 + oaiCstar) * ℓ * Real.log B ≤ Y := by
    have h1 : (1 + oaiCstar) * ℓ * Real.log B ≤ 4 * B * Real.log B := by
      have : (1 + oaiCstar) * ℓ ≤ 4 * B := by rw [hc]; nlinarith
      exact mul_le_mul_of_nonneg_right this hlog0
    have h2 : 4 * B * Real.log B ≤ B * B ^ (oaiEps / 2) / 2 := by nlinarith
    have h3 : 9 ≤ B * B ^ (oaiEps / 2) / 2 := by nlinarith
    rw [hYB]; linarith
  have hXexp : X = Real.exp (-((1 + oaiCstar) * ℓ * Real.log B)) := by
    rw [hX, Real.rpow_def_of_pos hB0]; congr 1; ring
  have he9 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
  have h5 : 10 * Real.exp (-Y) ≤ X := by
    rw [hXexp]
    calc 10 * Real.exp (-Y) ≤ Real.exp 9 * Real.exp (-Y) :=
          mul_le_mul_of_nonneg_right he9 (Real.exp_pos _).le
      _ = Real.exp (9 + -Y) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  rw [hsplit]
  have : X * B ^ (-(oaiCstar * ℓ)) ≤ X * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hX0.le
  linarith

/-! ### One line -/

/-- The kernel only sees the cutoffs of the labels in `D`. -/
theorem lineKernel_congr_cutoff (B : ℝ) (h : ℕ) {n : ℕ} {D : Finset ℕ} {w w' : ℕ → ℤ → ℝ}
    (hww : ∀ d ∈ D, w d = w' d) (ε : Fin n → Bool) (e : Fin n → D) :
    lineKernel B h w ε e = lineKernel B h w' ε e := by
  funext x
  unfold lineKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hww _ (e i).2]

/-- The fixed primes of a line lie in `S`. -/
theorem fixedSet_subset_bandSet {B : ℝ} {D : Finset ℕ} {n : ℕ}
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (e : Fin n → D) :
    fixedSet B n (extLab e) ⊆ bandSet B := by
  intro p hp
  have hp' := (Finset.mem_filter.1 hp).1
  unfold lineSupp at hp'
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp'
  exact hband _ (extLab_mem e (Finset.mem_range.1 hi)) hpi

/-- `R_d` is a function of the fixed coordinates (OAI, Proposition 14.1, "`R_d(n_F)`"). -/
theorem dependsOn_retained {h : ℕ} {B : ℝ} {D : Finset ℕ} {n : ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (ε : Fin n → Bool) (e : Fin n → D) :
    DependsOn (fixedSet B n (extLab e))
      (fun x : OmegaB B => tInd (Retained h B D ε e (liftΩ B x))) := by
  intro x y hxy
  refine tInd_congr (retained_congr h B D hsq ε e ?_)
  intro p hp
  have hpS : p ∈ bandSet B := fixedSet_subset_bandSet hband e hp
  have h1 := hxy ⟨p, hpS⟩ hp
  have hx := congrFun (resVec_liftΩ B x) ⟨p, hpS⟩
  have hy := congrFun (resVec_liftΩ B y) ⟨p, hpS⟩
  have h2 : resFin p (bandSet_coe_pos ⟨p, hpS⟩) (liftΩ B y) =
      resFin p (bandSet_coe_pos ⟨p, hpS⟩) (liftΩ B x) := by
    change resVec B (liftΩ B y) ⟨p, hpS⟩ = resVec B (liftΩ B x) ⟨p, hpS⟩
    rw [hx, hy, h1]
  exact (resFin_eq_iff p _ _ _).1 h2

theorem resAvg_nonneg' (B : ℝ) {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n) : 0 ≤ resAvg B f := by
  rw [resAvg_eq_avgΩ]; exact avgΩ_nonneg B fun x => hf _

/-- OAI Proposition 15.3 for one line, after the split of Proposition 14.1: with
`M = t(LJ + 1)`,
`|E K_d ∏_j 1_Y(n + b_j)| ≤ E |K_d| ∏_j 1_Y(n + b_j) (1 − R_d) + 2^M M! ∑_{L low} mainLL +
  2^M (2^M M!) ∑_{L err} E K⁺ I_L`. -/
theorem trace_line_bound {h : ℕ} {B : ℝ} {D : Finset ℕ} {n J : ℕ} (t : ℕ)
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hJ : ∀ d ∈ D, d.primeFactors.card ≤ J) (w w' : ℕ → ℤ → ℝ) (hww : ∀ d ∈ D, w d = w' d)
    (hw' : ∀ d x, 0 ≤ w' d x ∧ w' d x ≤ 1) (ε : Fin n → Bool) (e : Fin n → D) :
    |resAvg B (fun x => lineKernel B h w ε e x *
        ∏ j ∈ Finset.range (n + 1),
          (oaiY B h D).indicator (fun _ => (1 : ℝ)) (x + lineOffset h ε e j))| ≤
      resAvg B (fun x => |lineKernel B h w' ε e x| *
          (∏ j ∈ Finset.range (n + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
            (x + lineOffset h ε e j)) * tInd (¬ Retained h B D ε e x)) +
        oaiSieveCoef (t * (oaiSpecLen B * J + 1)) *
          ∑ L ∈ lowLists h B n (oaiSpecLen B) D t, mainLL h B D ε e w L +
        sieveErr (t * (oaiSpecLen B * J + 1)) *
          ∑ L ∈ errLists h B n (oaiSpecLen B) D (fixedSet B n (extLab e)) t,
            resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
              listInd h (pathOff h (extSgn ε) (extLab e)) L x) := by
  have hKK : lineKernel B h w' ε e = lineKernel B h w ε e :=
    (lineKernel_congr_cutoff B h hww ε e).symm
  rw [hKK]
  set F := fixedSet B n (extLab e) with hF
  set b := pathOff h (extSgn ε) (extLab e) with hb
  set P : ℤ → ℝ := fun x => ∏ j ∈ Finset.range (n + 1),
    (oaiY B h D).indicator (fun _ => (1 : ℝ)) (x + lineOffset h ε e j) with hP
  set Rt : ℤ → ℝ := fun x => tInd (Retained h B D ε e x) with hRt
  set Nt : ℤ → ℝ := fun x => tInd (¬ Retained h B D ε e x) with hNt
  set K : ℤ → ℝ := lineKernel B h w ε e with hK
  set Mc := oaiSieveCoef (t * (oaiSpecLen B * J + 1)) with hMc
  set Me := sieveErr (t * (oaiSpecLen B * J + 1)) with hMe
  have hP01 : ∀ x, 0 ≤ P x ∧ P x ≤ 1 := fun x =>
    prod_indicator_mem_Icc (oaiY B h D) (Finset.range (n + 1)) (fun j => x + lineOffset h ε e j)
  have hRN : ∀ x, Rt x + Nt x = 1 := fun x => by
    simp only [hRt, hNt]
    unfold tInd
    by_cases hR : Retained h B D ε e x <;> simp [hR]
  -- the split `1 = R_d + (1 − R_d)`
  have hsplit : avgΩ B (fun u => K (liftΩ B u) * P (liftΩ B u)) =
      avgΩ B (fun u => Rt (liftΩ B u) * (K (liftΩ B u) * P (liftΩ B u))) +
        avgΩ B (fun u => K (liftΩ B u) * P (liftΩ B u) * Nt (liftΩ B u)) := by
    rw [← avgΩ_add]
    congr 1
    funext u
    have := hRN (liftΩ B u)
    linear_combination (-(K (liftΩ B u) * P (liftΩ B u))) * this
  -- the discarded part
  have hcomp : |avgΩ B (fun u => K (liftΩ B u) * P (liftΩ B u) * Nt (liftΩ B u))| ≤
      resAvg B (fun x => |K x| * P x * Nt x) := by
    rw [resAvg_eq_avgΩ]
    refine (abs_avgΩ_le B _).trans (le_of_eq (congrArg (avgΩ B) (funext fun u => ?_)))
    rw [abs_mul, abs_mul, abs_of_nonneg (hP01 _).1, abs_of_nonneg (tInd_nonneg _)]
  -- the retained part: conditional triangle inequality
  have hdep : DependsOn F (fun u : OmegaB B => Rt (liftΩ B u)) := dependsOn_retained hsq hband ε e
  have hret := abs_avgΩ_mul_le F hdep (fun u => K (liftΩ B u) * P (liftΩ B u))
  have hPb : ∀ z, P z = ∏ j ∈ Finset.range (n + 1),
      (oaiY B h D).indicator (fun _ => (1 : ℝ)) (z + b j) := fun z =>
    Finset.prod_congr rfl fun j hj => by
      rw [hb, lineOffset_eq_pathOff h ε e (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have hpt : ∀ x : OmegaB B, |Rt (liftΩ B x)| *
      |avgΩ B (fun y => K (liftΩ B (mergeΩ F x y)) * P (liftΩ B (mergeΩ F x y)))| ≤
      Mc * ∑ L ∈ lowLists h B n (oaiSpecLen B) D t, Rt (liftΩ B x) *
          |avgΩ B (fun y => K (liftΩ B (mergeΩ F x y)) * listInd h b L (liftΩ B (mergeΩ F x y)))| +
        Me * ∑ L ∈ errLists h B n (oaiSpecLen B) D F t,
          avgΩ B (fun y => kerMaj B n (extLab e) b (liftΩ B (mergeΩ F x y)) *
            listInd h b L (liftΩ B (mergeΩ F x y))) := by
    intro x
    have herr0 : 0 ≤ Me * ∑ L ∈ errLists h B n (oaiSpecLen B) D F t,
        avgΩ B (fun y => kerMaj B n (extLab e) b (liftΩ B (mergeΩ F x y)) *
          listInd h b L (liftΩ B (mergeΩ F x y))) :=
      mul_nonneg (svl_sieveErr_nonneg _) (Finset.sum_nonneg fun L _ =>
        avgΩ_nonneg B fun y => mul_nonneg (kerMaj_nonneg _ _ _ _ _) (listInd_nonneg _ _ _ _))
    by_cases hR : Retained h B D ε e (liftΩ B x)
    · have h1 : Rt (liftΩ B x) = 1 := tInd_of_true hR
      rw [h1, abs_one, one_mul]
      simp only [one_mul]
      have hs := sieve_lists_pointwise (J := J) hsq hband hJ x hR.2.1 t
        (fun z => K (liftΩ B z)) (fun z => kerMaj B n (extLab e) b (liftΩ B z))
        (fun z => by
          have := abs_lineKernel_le_kerMaj B h w' hw' ε e (liftΩ B z)
          rw [hKK] at this
          exact this)
      simp only [hPb]
      exact hs
    · have h0 : Rt (liftΩ B x) = 0 := by
        simp only [hRt]; unfold tInd; simp [hR]
      rw [h0]
      simp only [abs_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
      exact herr0
  -- averaging over the fixed coordinates
  have havg : avgΩ B (fun x => |Rt (liftΩ B x)| *
      |avgΩ B (fun y => K (liftΩ B (mergeΩ F x y)) * P (liftΩ B (mergeΩ F x y)))|) ≤
      Mc * ∑ L ∈ lowLists h B n (oaiSpecLen B) D t, mainLL h B D ε e w L +
        Me * ∑ L ∈ errLists h B n (oaiSpecLen B) D F t,
          resAvg B (fun z => kerMaj B n (extLab e) b z * listInd h b L z) := by
    refine (avgΩ_mono B hpt).trans (le_of_eq ?_)
    rw [avgΩ_add, avgΩ_const_mul, avgΩ_const_mul, avgΩ_sum, avgΩ_sum]
    congr 2
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [resAvg_eq_avgΩ, avgΩ_eq_avgΩ_merge F
      (fun u => kerMaj B n (extLab e) b (liftΩ B u) * listInd h b L (liftΩ B u))]
  have hmain : |avgΩ B (fun u => K (liftΩ B u) * P (liftΩ B u))| ≤
      resAvg B (fun x => |K x| * P x * Nt x) +
        (Mc * ∑ L ∈ lowLists h B n (oaiSpecLen B) D t, mainLL h B D ε e w L +
          Me * ∑ L ∈ errLists h B n (oaiSpecLen B) D F t,
            resAvg B (fun z => kerMaj B n (extLab e) b z * listInd h b L z)) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have := hret.trans havg
    linarith
  rw [resAvg_eq_avgΩ]
  linarith

/-- An error list contributes only if its specifications qualify jointly; it then belongs to the
class `ErrCls` of OAI Lemma 15.2 ("joint qualification ... is inconsistent and contributes
zero"). -/
theorem trace_err_le_cls (h : ℕ) (B : ℝ) {D : Finset ℕ} {n : ℕ} (ε : Fin n → Bool)
    (e : Fin n → D) :
    ∑ L ∈ errLists h B n (oaiSpecLen B) D (fixedSet B n (extLab e)) (oaiT0 B),
        resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
          listInd h (pathOff h (extSgn ε) (extLab e)) L x) ≤
      ∑ L ∈ (entrySet h B n (oaiSpecLen B) D).powerset.filter (fun L => L.card ≤ 2 * oaiT0 B),
        tInd (ErrCls h B ε e L) *
          resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
            listInd h (pathOff h (extSgn ε) (extLab e)) L x) := by
  have hnn : ∀ L : Finset (ℕ × PathSpec),
      0 ≤ resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
        listInd h (pathOff h (extSgn ε) (extLab e)) L x) := fun L =>
    resAvg_nonneg' B fun x => mul_nonneg (kerMaj_nonneg _ _ _ _ _) (listInd_nonneg _ _ _ _)
  calc _ ≤ ∑ L ∈ errLists h B n (oaiSpecLen B) D (fixedSet B n (extLab e)) (oaiT0 B),
        tInd (ErrCls h B ε e L) *
          resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
            listInd h (pathOff h (extSgn ε) (extLab e)) L x) := by
        refine Finset.sum_le_sum fun L hL => ?_
        obtain ⟨-, -, W, hWL, hWc, hW⟩ := mem_errLists.1 hL
        by_cases hq : ∃ x : ℤ, ∀ c ∈ L, c.2.Qual h (x + pathOff h (extSgn ε) (extLab e) c.1)
        · rw [tInd_of_true ⟨hq, W, hWL, hWc, hW⟩, one_mul]
        · have h0 : (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
              listInd h (pathOff h (extSgn ε) (extLab e)) L x) = fun _ => 0 := by
            funext x
            have hx : ¬ ∀ c ∈ L, c.2.Qual h (x + pathOff h (extSgn ε) (extLab e) c.1) :=
              fun hx => hq ⟨x, hx⟩
            simp only [listInd_eq_ite, hx, ↓reduceIte, mul_zero]
          have h00 : resAvg B (fun _ => (0 : ℝ)) = 0 := by unfold resAvg; simp
          rw [h0, h00, mul_zero]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun L hL => ?_)
          fun L _ _ => mul_nonneg (tInd_nonneg _) (hnn L)
        obtain ⟨hsub, hcard, -⟩ := mem_errLists.1 hL
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hcard⟩

/-! ### Assembly -/

theorem sum_sum_add3 {α β : Type*} [Fintype α] [Fintype β] (A I S : α → β → ℝ) (c₁ c₂ : ℝ) :
    ∑ a, ∑ b, (A a b + c₁ * I a b + c₂ * S a b) =
      ∑ a, ∑ b, A a b + c₁ * ∑ a, ∑ b, I a b + c₂ * ∑ a, ∑ b, S a b := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- OAI, "Completion of the proof of Theorem 13.3": Lemma 16.6 (the retained conditional main
term, `OAIMainTermBound`) implies Theorem 13.3 in the form used in Section 17
(`OAIHighTrace`). -/
theorem oaiHighTrace_of_mainTerm (hM : OAIMainTermBound) : OAIHighTrace := by
  intro h hh τ hτ1 hτ2 C₀ hC₀ T hT
  obtain ⟨C, hC, hPC⟩ := priv_class_data h hh τ C₀ hτ1 hτ2 hC₀
  filter_upwards [oaiY_density h hh τ hτ2 C₀ hC₀, retained_complement_small h τ C₀ hC₀,
    list_class_small h τ C₀ C hC₀ hC, hPC, hM h hh τ hτ1 hτ2 C₀ hC₀ T hT,
    trace_sieveErr_le C₀ hC₀, trace_final_numerics]
    with B hdens hcomp hcls hdata hmain hN1 hN2
  intro H D hD
  have hsq : ∀ d ∈ D, Squarefree d := fun d hd => (hD.2.2 d hd).1
  have hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := fun d hd p hp => (hD.2.2 d hd).2.1 p hp
  have hJ : ∀ d ∈ D, d.primeFactors.card ≤ oaiJ C₀ B := fun d hd =>
    (labelsOK_of_admissible hD d hd).2.2
  have hDQ : ∀ d ∈ D, d ∣ oaiQ B := fun d hd =>
    dvd_oaiQ_of_admissible (hsq d hd) fun p hp => hband d hd hp
  refine ⟨oaiY B h D, fun x => oaiY_periodic h hDQ x, hdens H D hD, ?_⟩
  intro w hw
  -- cutoffs with values in `[0, 1]` for every `d`, agreeing with `w` on `D`
  set w' : ℕ → ℤ → ℝ := fun d => if d ∈ D then w d else fun _ => 0 with hw'def
  have hww : ∀ d ∈ D, w d = w' d := fun d hd => by simp [hw'def, hd]
  have hw01 : ∀ d x, 0 ≤ w' d x ∧ w' d x ≤ 1 := fun d x => by
    by_cases hd : d ∈ D
    · simp only [hw'def, hd, ↓reduceIte]; exact (hw d hd).1 x
    · simp only [hw'def, hd, ↓reduceIte]; norm_num
  obtain ⟨K, Mt, ι, Δ, tests, Dmax, hM0, hMle, hK, hDmax, htri, hΔ, hcl⟩ := hdata H D hD
  set Mm := oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) with hMm
  have hclsB := hcls H D hD (2 * oaiT0 B) (sieveErr Mm) le_rfl (svl_sieveErr_nonneg _) hN1
    (ErrCls h B) K Mt Δ tests Dmax hM0 hMle hK hDmax htri hΔ hcl
  have hcompB := hcomp H D hD w' hw01
  have hmainB := hmain H D hD w hw
  set ℓ := oaiEll B with hℓ
  -- the bound for one line
  have hline : ∀ (ε : Fin ℓ → Bool) (e : Fin ℓ → D),
      (if lineOffset h ε e ℓ = 0 then
        |resAvg B (fun n => lineKernel B h w ε e n *
          ∏ j ∈ Finset.range (ℓ + 1),
            (oaiY B h D).indicator (fun _ => (1 : ℝ)) (n + lineOffset h ε e j))| else 0) ≤
      resAvg B (fun x => |lineKernel B h w' ε e x| *
          (∏ j ∈ Finset.range (ℓ + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
            (x + lineOffset h ε e j)) * tInd (¬ Retained h B D ε e x)) +
        oaiSieveCoef Mm * (if lineOffset h ε e ℓ = 0 then
          ∑ L ∈ lowLists h B ℓ (oaiSpecLen B) D (oaiT0 B), mainLL h B D ε e w L else 0) +
        sieveErr Mm *
          ∑ L ∈ (entrySet h B ℓ (oaiSpecLen B) D).powerset.filter
              (fun L => L.card ≤ 2 * oaiT0 B),
            tInd (ErrCls h B ε e L) *
              resAvg B (fun x => kerMaj B ℓ (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
                listInd h (pathOff h (extSgn ε) (extLab e)) L x) := by
    intro ε e
    have hc0 : 0 ≤ resAvg B (fun x => |lineKernel B h w' ε e x| *
        (∏ j ∈ Finset.range (ℓ + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
          (x + lineOffset h ε e j)) * tInd (¬ Retained h B D ε e x)) :=
      resAvg_nonneg' B fun x => mul_nonneg (mul_nonneg (abs_nonneg _)
        (prod_indicator_mem_Icc _ _ _).1) (tInd_nonneg _)
    have he0 : 0 ≤ sieveErr Mm *
        ∑ L ∈ (entrySet h B ℓ (oaiSpecLen B) D).powerset.filter
            (fun L => L.card ≤ 2 * oaiT0 B),
          tInd (ErrCls h B ε e L) *
            resAvg B (fun x => kerMaj B ℓ (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
              listInd h (pathOff h (extSgn ε) (extLab e)) L x) :=
      mul_nonneg (svl_sieveErr_nonneg _) (Finset.sum_nonneg fun L _ =>
        mul_nonneg (tInd_nonneg _) (resAvg_nonneg' B fun x =>
          mul_nonneg (kerMaj_nonneg _ _ _ _ _) (listInd_nonneg _ _ _ _)))
    by_cases hcl0 : lineOffset h ε e ℓ = 0
    · simp only [hcl0, ↓reduceIte]
      have h1 := trace_line_bound (h := h) (B := B) (J := oaiJ C₀ B) (oaiT0 B) hsq hband hJ w w' hww
        hw01 ε e
      have h2 := mul_le_mul_of_nonneg_left (trace_err_le_cls h B ε e)
        (svl_sieveErr_nonneg Mm)
      linarith
    · simp only [hcl0, ↓reduceIte, mul_zero, add_zero]
      linarith
  -- summing over lines
  have hsum := Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) =>
    Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hline ε e
  rw [sum_sum_add3] at hsum
  linarith

end

end GelfondSarnak.Morphic
