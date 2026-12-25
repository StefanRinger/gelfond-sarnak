import GelfondSarnak.PisotNumeration.CTermMarkVM
import GelfondSarnak.PisotNumeration.CTermModesCore

/-!
# `Λ`-weighted failures at fixed `w` (`c:marker-failure` (2))

Paper, Lemma `c:marker-failure` (2).  At fixed `w` (hence fixed trial levels) the separated
trial count with the weights `Λ(n)` gives
`∑_{fail} Λ(n) ≤ q^T ψ(N) + 3^T max_F |∑ Λ(n)e(θ_F(P(n) + b))|`, and the finitely many nonzero
modes are `o(N)` (`cterm_irrational`, `cterm_liouville`, `cterm_vm_small`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The main term `q^T ≤ C H^{−c}` for `T + 1 ≥ w/(6G)`. -/
theorem cterm_qT_le (hβ : 1 < β) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (G : ℕ) (hG : 1 ≤ G) :
    ∃ c01 C01 : ℝ, 0 < c01 ∧ 0 < C01 ∧ ∀ w T : ℕ, w ≤ 6 * G * (T + 1) →
      q ^ T ≤ C01 * (β ^ w : ℝ) ^ (-c01) := by
  set q' : ℝ := max q (1 / 2) with hq'
  have hq'0 : 0 < q' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq'1 : q' < 1 := max_lt hq1 (by norm_num)
  have hlq : Real.log q' < 0 := Real.log_neg hq'0 hq'1
  have hℓ0 : 0 < Real.log β := Real.log_pos hβ
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  refine ⟨-Real.log q' / (6 * G * Real.log β), 1 / q', div_pos (by linarith) (by positivity),
    by positivity, fun w T hTw => ?_⟩
  have hTr : (w : ℝ) / (6 * G) ≤ (T : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (w : ℝ) ≤ 6 * G * (T + 1) := by exact_mod_cast hTw
    linarith
  have h1 : q' ^ (T + 1) = Real.exp (((T : ℝ) + 1) * Real.log q') := by
    rw [← Real.exp_log hq'0, ← Real.exp_nat_mul, Real.exp_log hq'0]; push_cast; ring_nf
  have h2 : ((T : ℝ) + 1) * Real.log q' ≤ (w : ℝ) / (6 * G) * Real.log q' :=
    mul_le_mul_of_nonpos_right hTr hlq.le
  have h3 : (β ^ w : ℝ) ^ (-(-Real.log q' / (6 * G * Real.log β))) =
      Real.exp ((w : ℝ) / (6 * G) * Real.log q') := by
    rw [cterm_pow_rpow_eq hβ]; congr 1; field_simp
  have h4 : q' ^ T = q' ^ (T + 1) / q' := by rw [pow_succ]; field_simp
  calc q ^ T ≤ q' ^ T := pow_le_pow_left₀ hq0 (le_max_left _ _) T
    _ = q' ^ (T + 1) / q' := h4
    _ ≤ Real.exp ((w : ℝ) / (6 * G) * Real.log q') / q' := by
        rw [h1]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 h2) hq'0.le
    _ = 1 / q' * (β ^ w : ℝ) ^ (-(-Real.log q' / (6 * G * Real.log β))) := by rw [h3]; ring

/-- The bounded nonzero frequency families form a finite set. -/
theorem cterm_families_finite (T d m : ℕ) :
    {F : Fin T → Fin d → ℤ | (∀ i k, |F i k| ≤ m) ∧ F ≠ 0}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin T => Set.pi Set.univ fun _ : Fin d =>
    Set.Icc (-(m : ℤ)) m) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro F hF i _ k _
  exact abs_le.1 (hF.1 i k)

open Classical in
/-- Paper: c:marker-failure (2), proof. The `Λ`-weighted separated trial count at fixed levels:
`∑_{fail} Λ(n) ≤ q^T(log 4 + 4)N + 3^T ηN` for all large `N`, uniformly in `b`. -/
theorem cterm_band_vm (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) (cF : Fld β)
    (hc : 0 < (cF : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (p : Fin (dimP β) → ℝ) :
    ∃ (G0 h1 : ℕ) (q : ℝ), 1 ≤ G0 ∧ 0 ≤ q ∧ q < 1 ∧ ∀ G, G0 ≤ G → ∀ h0, h1 ≤ h0 → ∀ T : ℕ,
      ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ b : ℤ,
        ∑ n ∈ (Icc 1 N).filter (fun n => ∀ i : Fin T, ¬ ∀ k,
            dZ (ctermY β (((intEval P n + b : ℤ) : ℝ) / (cF : ℝ)) (ctermLev h0 G i) k - p k) < ε),
          ArithmeticFunction.vonMangoldt n ≤
            q ^ T * ((Real.log 4 + 4) * N) + 3 ^ T * (η * N) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨m, hm⟩ := cterm_exists_m (d := dimP β) hε hε2
  have hlc' : P.leadingCoeff ≠ 0 := hlc.ne'
  obtain ⟨G1, h1, hirr⟩ := cterm_irrational hP hint cF hc P.leadingCoeff hlc' m
  refine ⟨max G1 1, h1, ctermQ (dimP β) m ε, le_max_right _ _, cterm_Q_nonneg _ _ _, hm,
    fun G hG h0 hh0 T η hη => ?_⟩
  have hGG1 : G1 ≤ G := le_of_max_le_left hG
  set S := {F : Fin T → Fin (dimP β) → ℤ | (∀ i k, |F i k| ≤ m) ∧ F ≠ 0} with hS
  have hSf : S.Finite := cterm_families_finite T (dimP β) m
  -- each nonzero mode is eventually small
  have hmode : ∀ F ∈ S, ∀ᶠ N : ℕ in atTop, ∀ b : ℝ,
      ‖∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e (ctermLam β (ctermLev h0 G) F / (cF : ℝ) * ((ctermPR P).eval (n : ℝ) + b))‖ ≤
          η * N := by
    intro F hF
    have hx := hirr G hGG1 h0 hh0 T F hF.1 hF.2
    obtain ⟨γ, hγ, hL⟩ := cterm_liouville _ hx
    refine cterm_vm_small P hdeg hlc (dimP β) hγ (fun num q hq => ?_) hη
    have := hL num q hq
    rw [cterm_lamF_coe] at this
    rwa [show ctermLam β (ctermLev h0 G) F / (cF : ℝ) * (P.leadingCoeff : ℝ) =
      (P.leadingCoeff : ℝ) / (cF : ℝ) * ctermLam β (ctermLev h0 G) F by ring]
  have hall := (eventually_all_finite hSf).2 hmode
  filter_upwards [hall, eventually_ge_atTop 1] with N hN hN1 b
  have hcount := cterm_trial_count (Icc 1 N) (fun n => ArithmeticFunction.vonMangoldt n)
    (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    (fun n => (((intEval P n + b : ℤ) : ℝ) / (cF : ℝ))) m hε hε2 p (ctermLev h0 G (T := T))
    (η * N) (by positivity) (fun F hFb hF0 => ?_)
  · refine hcount.trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (cterm_Q_nonneg _ _ _) _)
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have := cterm_maj_sum_cheb hNr Targets.ArithmeticWeight.vonMangoldt 1 N le_rfl le_rfl
    simpa [cTermMaj, Targets.ArithmeticWeight.value] using this
  · have h := hN F ⟨hFb, hF0⟩ b
    refine le_of_eq_of_le ?_ h
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [cterm_input_eq hPI]
    congr 1
    ring_nf

end GelfondSarnak.PisotNumeration
