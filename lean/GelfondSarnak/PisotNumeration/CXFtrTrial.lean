import GelfondSarnak.PisotNumeration.CXFtuResetStmt
import GelfondSarnak.PisotNumeration.CTermMarkReset
import GelfondSarnak.PisotNumeration.CTermMarkC3
import GelfondSarnak.PisotNumeration.CNegSCell
import GelfondSarnak.PisotNumeration.CNegSDig
import GelfondSarnak.PisotNumeration.CSepRho

/-!
# Box trials at negative depths

Paper, Lemma `c:marker-failure` (proof) transported to the negative places, as used in the
proof of Theorem `c:full-automata` ("Weyl's inequality and fixed-gap Fourier trials give the
negative reset bound"), with `c:negative-frequency`.

* `cxftr_neg_reset_trial`: a box test of the point `p_{−j}(v) = physPoint(−vβ^j)` (`cnegPt`)
  forces the negative reset word `ρ = 0^{g₀}z` at the places `−(j + J + |ρ|), …, −(j + J + 1)`:
  the box test of `cterm_reset_trial` for the input `vβ^K` reads the digits of `vβ^K` below `K`,
  which are negative digits of `v` (`cnegS_digitAt_shift_lt`).
* `cxftr_neg_trial_count`: the product-trial majorant `cterm_trial_count` at the points
  `p_{−j_i}(v_n)`: the nonzero modes are the phases `e(−v_n ∑_i φ_{j_i}(F_i))` with the negative
  frequencies `φ_j(k) = ∑_{σ ≠ 1} ξ(k)^σ β_σ^j` (`cnegFreq`).
* Real-variable lemmas for the two reset counts: the sample values `v(n) = P(n) + b` as
  polynomial values (`cxftr_v_eq`), powers of `ρ` and of the trial mean in exponential form,
  the conditions of the Weyl bound and the height condition of `c:negative-frequency`.
* `cxftr_theta_bounds`: for `G`-separated depths `m₀ + Gi` the joint frequency is
  `∑_i φ_{m₀+Gi}(F_i) = φ_{m₀}(k_F)`, `k_F = ∑_i F_iA^{Gi} ≠ 0` (geometric dominance at the real
  place), `‖k_F‖ ≤ T m C_A^{GT}`; hence `c:negative-frequency` gives
  `ρ^{m₀}e^{−δ'm₀} ≤ |∑_i φ_{m₀+Gi}(F_i)| ≤ C ρ^{m₀}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The negative reset from a box test -/

/-- `p_{K−j}(zβ^K) = p_{−j}(z)`. -/
theorem cxftr_ctermY_shift (hβ : 1 < β) (z : ℝ) {j K : ℕ} (hjK : j ≤ K) :
    ctermY β (z * β ^ K) (K - j) = cnegPt β j z := by
  unfold ctermY cnegPt
  congr 1
  have hb : β ^ (K - j) ≠ 0 := pow_ne_zero _ (by linarith)
  have e : β ^ K = β ^ j * β ^ (K - j) := by rw [← pow_add, Nat.add_sub_cancel' hjK]
  rw [e]
  field_simp

/-- Paper: c:marker (with the reset word) at the negative places, used in c:full-automata.
A box test of `p_{−j}(v)` forces the negative reset word `ρ = 0^{g₀}z` at the negative places
`−(j + J + |ρ|), …, −(j + J + 1)`. -/
theorem cxftr_neg_reset_trial (hW : WeakFiniteness) (hP : IsPisot β) {S : Type} [Fintype S]
    [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) :
    ∃ (J : ℕ) (p : Fin (dimP β) → ℝ) (ε : ℝ), 0 < ε ∧
      ∀ v j : ℕ, (∀ k, dZ (cnegPt β j (v : ℝ) k - p k) < ε) →
        cxftbNegLFAt β v (j + J) (cTermRho Fr).length = toLetters β (cTermRho Fr) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨K, J₀, p, ε, hε, hres⟩ := cterm_reset_trial hW hP Fr
  refine ⟨J₀ + K, p, ε, hε, fun v j hbox => ?_⟩
  set n := (cTermRho Fr).length with hn
  set Kt := j + (J₀ + K) + n with hKt
  have hx : 0 ≤ (v : ℝ) * β ^ Kt := by positivity
  have h := hres _ hx (J₀ + K + n) (by omega) (fun k => by
    rw [show J₀ + K + n = Kt - j by omega, cxftr_ctermY_shift hβ _ (by omega)]
    exact hbox k)
  rw [show J₀ + K + n - J₀ - K - n = 0 by omega] at h
  unfold cTermResetAt digitsLF at h
  unfold cxftbNegLFAt
  congr 1
  refine Eq.trans ?_ h
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [zero_add, cnegS_digitAt_shift_lt hβ (Nat.cast_nonneg v) (show i < Kt by omega)]

/-! ### The trial count at negative depths -/

/-- `e(v ξ(F)β^j) = e(−v φ_j(F))` for integers `v`. -/
theorem cxftr_e_xiF_pow (F : Fin (dimP β) → ℤ) (j : ℕ) (v : ℤ) :
    e ((v : ℝ) * (xiF β F * β ^ j)) = e (-((v : ℝ) * (cnegFreq β F j).re)) := by
  have h := congrArg Complex.re (cnegS_xiF_pow_eq F j)
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.intCast_re] at h
  rw [calg_xiF_vecMul_pow] at h
  rw [mul_comm (xiF β F), h]
  rw [show (v : ℝ) * ((((F ᵥ* calgA β ^ j) (calgIdx0 β)) : ℤ) - (cnegFreq β F j).re) =
      -((v : ℝ) * (cnegFreq β F j).re) + ((v * (F ᵥ* calgA β ^ j) (calgIdx0 β) : ℤ) : ℝ) by
    push_cast; ring]
  exact e_add_int _ _

open Classical in
/-- Paper: c:marker-failure (proof) at negative depths. The number of `n ∈ S` whose points
`p_{−j_i}(v_n)` fail all `T` box tests is at most `q^T #S + 3^T E`, where `E` bounds the nonzero
modes `∑_{n ∈ S} e(−v_n ∑_i φ_{j_i}(F_i))`, `0 < |F| ≤ m`. -/
theorem cxftr_neg_trial_count (hβ : 1 < β) {ι : Type*} (S : Finset ι) (v : ι → ℤ) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (p : Fin (dimP β) → ℝ) {T : ℕ} (j : Fin T → ℕ)
    (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ F : Fin T → Fin (dimP β) → ℤ, (∀ i k, |F i k| ≤ m) → F ≠ 0 →
      ‖∑ n ∈ S, e ((v n : ℝ) * -(∑ i, (cnegFreq β (F i) (j i)).re))‖ ≤ E) :
    (((S.filter fun n => ∀ i, ¬ ∀ k, dZ (cnegPt β (j i) (v n : ℝ) k - p k) < ε).card : ℕ) : ℝ) ≤
      ctermQ (dimP β) m ε ^ T * S.card + 3 ^ T * E := by
  set K := ∑ i, j i with hK
  have hjK : ∀ i, j i ≤ K := fun i =>
    Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hY : ∀ n i, ctermY β ((v n : ℝ) * β ^ K) (K - j i) = cnegPt β (j i) (v n : ℝ) :=
    fun n i => cxftr_ctermY_shift hβ _ (hjK i)
  have h := cterm_trial_count S (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun n => (v n : ℝ) * β ^ K) m hε hε2 p (fun i => K - j i) E hE0 ?_
  · simp only [sum_const, nsmul_eq_mul, mul_one, hY] at h
    exact h
  intro F hF hF0
  refine le_trans (le_of_eq ?_) (hE F hF hF0)
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_one, one_mul]
  have e1 : (v n : ℝ) * β ^ K * ctermLam β (fun i => K - j i) F =
      ∑ i, (v n : ℝ) * (xiF β (F i) * β ^ j i) := by
    unfold ctermLam
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hb : β ^ (K - j i) ≠ 0 := pow_ne_zero _ (by linarith)
    have e : β ^ K = β ^ j i * β ^ (K - j i) := by rw [← pow_add, Nat.add_sub_cancel' (hjK i)]
    rw [e]
    field_simp
  rw [e1, e_sum]
  simp_rw [cxftr_e_xiF_pow]
  rw [← e_sum]
  congr 1
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-! ### The joint frequency of separated depths -/

theorem cxftr_calgXi_sum {T : ℕ} (k : Fin T → Fin (dimP β) → ℤ) :
    calgXi β (∑ i, k i) = ∑ i, calgXi β (k i) := by
  unfold calgXi
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.sum_apply]
  push_cast
  rw [Finset.sum_mul]

theorem cxftr_xiF_sum {T : ℕ} (k : Fin T → Fin (dimP β) → ℤ) :
    xiF β (∑ i, k i) = ∑ i, xiF β (k i) := by
  rw [← coe_calgXi, cxftr_calgXi_sum]
  simp_rw [← coe_calgXi]
  push_cast
  rfl

/-- `∑_i φ_{m₀+Gi}(F_i) = φ_{m₀}(∑_i F_iA^{Gi})`. -/
theorem cxftr_freq_family {T : ℕ} (F : Fin T → Fin (dimP β) → ℤ) (m₀ G : ℕ) :
    ∑ i, cnegFreq β (F i) (m₀ + G * i) =
      cnegFreq β (∑ i, F i ᵥ* (calgA β ^ (G * (i : ℕ)))) m₀ := by
  classical
  unfold cnegFreq
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [cxftr_calgXi_sum, map_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [calgXi_vecMul_pow, map_mul, map_pow, pow_add]
  ring

/-! ### Elementary exponent estimates for the reset counts -/

/-- The value of `v(n) = P(n) + b` on positive inputs, as a real polynomial value. -/
theorem cxftr_v_eq {P : Polynomial ℚ} (hPI : IntegerValued P)
    (hPnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (((intEval P n).toNat + b : ℕ) : ℝ) = (ctermPR P).eval (n : ℝ) + b := by
  have h0 : 0 ≤ intEval P n := by unfold intEval; exact Int.floor_nonneg.2 (hPnn n hn)
  rw [cterm_PR_eval_nat, ← cterm_intEval_cast hPI n]
  push_cast
  rw [show (((intEval P n).toNat : ℕ) : ℝ) = ((intEval P n : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg h0]

/-- `ρ^k = e^{−λk}`, `λ = −log ρ`. -/
theorem cxftr_pow_eq_exp {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ρ ^ k = Real.exp (-(-Real.log ρ * k)) := by
  rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ]

theorem cxftr_x_le_exp (x : ℝ) : x ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-- `(Cρ^k)^κ = C^κ e^{−λκk}`. -/
theorem cxftr_rpow_rho {ρ Cup κs : ℝ} (hρ0 : 0 < ρ) (hCup : 0 ≤ Cup) (k : ℕ) :
    (Cup * ρ ^ k) ^ κs = Cup ^ κs * Real.exp (-(-Real.log ρ * κs * k)) := by
  rw [Real.mul_rpow hCup (by positivity), cxftr_pow_eq_exp hρ0, ← Real.exp_mul]
  congr 2
  ring

/-- The trial mean: `q^T ≤ q'^{-1} e^{t log q'}` for `q ≤ q' < 1` and `t ≤ T + 1`. -/
theorem cxftr_q_pow {q q' t : ℝ} {T : ℕ} (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq'0 : 0 < q')
    (hq'1 : q' < 1) (hT : t ≤ T + 1) :
    q ^ T ≤ 1 / q' * Real.exp (t * Real.log q') := by
  have hlq : Real.log q' < 0 := Real.log_neg hq'0 hq'1
  have h1 : q ^ T ≤ q' ^ T := pow_le_pow_left₀ hq0 hqq T
  have h2 : q' ^ (T + 1) = Real.exp (((T : ℝ) + 1) * Real.log q') := by
    rw [← Real.exp_log hq'0, ← Real.exp_nat_mul, Real.exp_log hq'0]; push_cast; ring_nf
  have h3 : ((T : ℝ) + 1) * Real.log q' ≤ t * Real.log q' :=
    mul_le_mul_of_nonpos_right hT hlq.le
  have h5 : q' ^ T = q' ^ (T + 1) / q' := by rw [pow_succ]; field_simp
  rw [h5, h2] at h1
  calc q ^ T ≤ Real.exp (((T : ℝ) + 1) * Real.log q') / q' := h1
    _ ≤ Real.exp (t * Real.log q') / q' :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.2 h3) hq'0.le
    _ = 1 / q' * Real.exp (t * Real.log q') := by ring

/-- `3^T ≤ e^{t log 3}` for `T ≤ t`. -/
theorem cxftr_three_pow {T : ℕ} {t : ℝ} (hT : (T : ℝ) ≤ t) :
    (3 : ℝ) ^ T ≤ Real.exp (t * Real.log 3) := by
  rw [← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_nat_mul,
    Real.exp_log (show (0 : ℝ) < 3 by norm_num), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hT (Real.log_nonneg (by norm_num))

/-- The trial count `T = ⌊w/G⌋`: `T ≤ w/G ≤ T + 1`. -/
theorem cxftr_div_bounds (w G : ℕ) (hG : 1 ≤ G) :
    ((w / G : ℕ) : ℝ) ≤ (w : ℝ) / G ∧ (w : ℝ) / G ≤ ((w / G : ℕ) : ℝ) + 1 := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  constructor
  · rw [le_div_iff₀ hGr]
    have : ((w / G * G : ℕ) : ℝ) ≤ w := by exact_mod_cast Nat.div_mul_le_self w G
    push_cast at this; linarith
  · rw [div_le_iff₀ hGr]
    have h1 : w < (w / G + 1) * G := by
      have := Nat.lt_div_mul_add (a := w) (show 0 < G by omega)
      linarith
    have : (w : ℝ) < ((w / G + 1) * G : ℕ) := by exact_mod_cast h1
    push_cast at this; linarith

/-- The lower Weyl condition: `N^{−1/2} ≤ |θ| a` from `e^{−a'} ≤ |θ|`, `a' + |log a| ≤ log N/2`. -/
theorem cxftr_weyl_lo {N : ℕ} (hN : (0 : ℝ) < N) {a θ lc : ℝ} (hlc : 0 < lc)
    (hθ : Real.exp (-a) ≤ |θ|) (ha : a + |Real.log lc| ≤ Real.log N / 2) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |θ| * lc := by
  have h1 : Real.exp (-a) * Real.exp (Real.log lc) ≤ |θ| * lc := by
    rw [Real.exp_log hlc]; exact mul_le_mul_of_nonneg_right hθ hlc.le
  refine le_trans ?_ h1
  rw [Real.rpow_def_of_pos hN, ← Real.exp_add, Real.exp_le_exp]
  have := neg_abs_le (Real.log lc)
  linarith

/-- `x ≤ 1` from `x ≤ K e^{−t}` and `|log K| ≤ t`. -/
theorem cxftr_le_one_of_log {x K t : ℝ} (hK : 0 < K) (hx : x ≤ K * Real.exp (-t))
    (ht : |Real.log K| ≤ t) : x ≤ 1 := by
  refine hx.trans ?_
  rw [← Real.exp_log hK, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
  have := le_abs_self (Real.log K)
  linarith

/-- The height condition: `w m C^w ≤ e^{ηm₀}` from `(m + log C)w ≤ ηm₀`. -/
theorem cxftr_height {w m : ℕ} {CA η m₀ : ℝ} (hCA : 0 < CA)
    (h : ((m : ℝ) + Real.log CA) * w ≤ η * m₀) :
    (w : ℝ) * m * CA ^ w ≤ Real.exp (η * m₀) := by
  have h1 : (w : ℝ) * m ≤ Real.exp (w * m) := cxftr_x_le_exp _
  have h2 : CA ^ w = Real.exp (w * Real.log CA) := by
    rw [← Real.exp_log hCA, ← Real.exp_nat_mul, Real.exp_log hCA]
  rw [h2]
  calc (w : ℝ) * m * Real.exp (w * Real.log CA) ≤
      Real.exp (w * m) * Real.exp (w * Real.log CA) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (w * m + w * Real.log CA) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (η * m₀) := by rw [Real.exp_le_exp]; linarith

/-- `w ≤ ⌈a⌉ + k ≤ w` gives `a ≤ w`. -/
theorem cxftr_le_of_ceil {a : ℝ} {k w : ℕ} (h : ⌈a⌉₊ + k ≤ w) : a ≤ w := by
  have h1 := Nat.le_ceil a
  have h3 : ((⌈a⌉₊ + k : ℕ) : ℝ) ≤ w := by exact_mod_cast h
  push_cast at h3
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end GelfondSarnak.PisotNumeration
