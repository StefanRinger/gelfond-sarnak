import GelfondSarnak.LocalLimit.SelectedDigits
import GelfondSarnak.LocalLimit.ModelMoments

/-!
# Characteristic function near the inactive frequencies

Proves Paper Lemma `b:local-limit-near-zero` (`appendices/integer-laws.tex`): for any fixed
`C₁ > 0`, uniformly for `|t| ≤ T₀ = C₁ * √(log L / L)` and every residue class `r : ZMod M`
(`d ∣ M`),

`‖ν_r(e(t s_q(⌊P(n)⌋))) - m_r * e(t μ_q L) * exp(-2 π² v_q t² L)‖ ≤ C * (|t| * w + L^(-3))`

for all sufficiently large `N`, without dividing by `m_r`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLimit

open scoped BigOperators
open Filter Polynomial Targets

noncomputable section

/-- The near-zero half-width `T₀ = C₁ * √(log L / L)`. -/
def lltNearZeroWidth (q g N : ℕ) (C₁ : ℝ) : ℝ :=
  C₁ * Real.sqrt (Real.log (lltLength q g N) / lltLength q g N)

/-- Truncated middle digit sum `S'(n) = ∑_{j ∈ J} ε_j(⌊P(n)⌋)`. -/
def lltMiddleDigitSum (q g N : ℕ) (P : Polynomial ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ lltDigitWindow q g N, (polyDigit q P j n : ℝ)

/-- Centered middle digit sum `W(n) = S'(n) - μ_q |J|`. -/
def lltCenteredMiddleSum (q g N : ℕ) (P : Polynomial ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ lltDigitWindow q g N, ((polyDigit q P j n : ℝ) - muQ q)

/-- Lipschitz bound `‖e(x) - e(y)‖ ≤ 2π |x - y|` for real arguments. -/
theorem norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add]; congr 2; ring
  rw [hfac, norm_mul, norm_e, one_mul]
  have ht := norm_cexp_I_sub_taylor (2 * Real.pi * (x - y)) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, Nat.factorial_one] at ht
  have heq : Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) = e (x - y) := by
    rw [e_eq_exp]
  rw [heq] at ht
  refine ht.trans_eq ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- Moment comparison (`b:local-limit-moment-comparison`, eq. (594)):
for every `k ≤ (log L)^2`, `|ν_r(W^k) - m_r * E[(W*)^k]| ≤ (q² L)^k * exp (-c_sd * w)`. -/
theorem llt_moment_comparison {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (d M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hdM : d ∣ M) (aProg : ℤ) (primeStarts : Bool) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ (r : ZMod M) (k : ℕ),
          (k : ℝ) ≤ (Real.log (lltLength q P.natDegree N)) ^ 2 →
          |lltClassExpectR P N primeStarts d M aProg r
              (fun n => (lltCenteredMiddleSum q P.natDegree N P n) ^ k) -
            lltClassMass P N primeStarts d M aProg r *
              modelExpectR q (lltDigitWindow q P.natDegree N).card
                (fun ξ => (modelSum q (lltDigitWindow q P.natDegree N).card ξ) ^ k)| ≤
            ((q : ℝ) ^ 2 * lltLength q P.natDegree N) ^ k *
              Real.exp (-c * (lltWidth q P.natDegree N : ℝ)) := by
  let g := P.natDegree
  obtain ⟨c, hc_pos, hsd_ev⟩ := selected_digits_estimate hq P hg hlead hInt d M hd hM hdM aProg primeStarts
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hsd_ev, (tendsto_lltWidth_atTop (g := g) hq (by omega)).eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_lltLength_atTop (g := g) hq (by omega)).eventually (eventually_ge_atTop (1 : ℝ))]
    with N hsd hw1 hL1
  intro r k hk
  set J := lltDigitWindow q g N
  set m := J.card
  let eJ : Fin m ≃ J := (Fintype.equivFinOfCardEq (show Fintype.card J = m from Fintype.card_coe J)).symm
  have hm_le_L : (m : ℝ) ≤ lltLength q g N := by
    have hw_pos : 1 ≤ lltWidth q g N := by exact_mod_cast hw1
    have hcard2 : m ≤ Nat.floor (lltLength q g N) := by
      simp only [m, J, lltDigitWindow, Nat.card_Icc]; omega
    exact ((Nat.cast_le (α := ℝ)).mpr hcard2).trans (Nat.floor_le (by linarith))
  -- W(n)^k = ∑_{f : Fin k → J} ∑_{b : Fin k → Fin q} ∏ centeredDigit (b i) * 1_{digit(f i) = b i}
  have hpow_actual (n : ℕ) (hnn : nonnegativeArgument P.eval n) :
      (lltCenteredMiddleSum q g N P n) ^ k =
        ∑ f : Fin k → J, ∑ b : Fin k → Fin q,
          (∏ i : Fin k, centeredDigit q (b i)) *
            (∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) := by
    unfold lltCenteredMiddleSum
    rw [← Finset.sum_coe_sort J, Fintype.sum_pow]
    apply Finset.sum_congr rfl; intro f _
    have hdig (i : Fin k) : polyDigit q P (f i).val n < q := Nat.mod_lt _ (by omega)
    let b0 : Fin k → Fin q := fun i => ⟨polyDigit q P (f i).val n, hdig i⟩
    rw [Finset.sum_eq_single b0]
    · have h1 : (∏ i : Fin k, if polyDigit q P (f i).val n = (b0 i).val then (1 : ℝ) else 0) = 1 := by
        simp [b0]
      rw [h1, mul_one]
      apply Finset.prod_congr rfl; intro i _; rfl
    · intro b _ hne
      have hdiff : ∃ i : Fin k, polyDigit q P (f i).val n ≠ (b i).val := by
        by_contra hall; push Not at hall
        apply hne; funext i; exact Fin.ext (hall i).symm
      obtain ⟨i, hi⟩ := hdiff
      have h0 : (∏ j : Fin k, if polyDigit q P (f j).val n = (b j).val then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [h0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ b0))
  have hpow_model (ξ : Fin m → Fin q) :
      (modelSum q m ξ) ^ k =
        ∑ f : Fin k → J, ∑ b : Fin k → Fin q,
          (∏ i : Fin k, centeredDigit q (b i)) *
            (∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0) := by
    unfold modelSum
    rw [← Equiv.sum_comp eJ.symm, Fintype.sum_pow]
    apply Finset.sum_congr rfl; intro f _
    let b0 : Fin k → Fin q := fun i => ξ (eJ.symm (f i))
    rw [Finset.sum_eq_single b0]
    · simp [b0]
    · intro b _ hne
      have hdiff : ∃ i : Fin k, ξ (eJ.symm (f i)) ≠ b i := by
        by_contra hall; push Not at hall
        apply hne; funext i; exact (hall i).symm
      obtain ⟨i, hi⟩ := hdiff
      have h0 : (∏ j : Fin k, if ξ (eJ.symm (f j)) = b j then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [h0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ b0))
  -- Rewrite actual and model expectations using the double sum over (f, b)
  have hact_eq : lltClassExpectR P N primeStarts d M aProg r
        (fun n => (lltCenteredMiddleSum q g N P n) ^ k) =
      ∑ f : Fin k → J, ∑ b : Fin k → Fin q,
        (∏ i : Fin k, centeredDigit q (b i)) *
          lltClassExpectR P N primeStarts d M aProg r
            (fun n => ∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) := by
    unfold lltClassExpectR
    have : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          originalLocalLimitWeight P N primeStarts d aProg n * (lltCenteredMiddleSum q g N P n) ^ k =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          ∑ f : Fin k → J, ∑ b : Fin k → Fin q,
            (∏ i : Fin k, centeredDigit q (b i)) *
              (originalLocalLimitWeight P N primeStarts d aProg n *
                ∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro n _
      by_cases hnn : nonnegativeArgument P.eval n
      · rw [hpow_actual n hnn, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro f _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; ring
      · have hz : originalLocalLimitWeight P N primeStarts d aProg n = 0 := by
          simp [originalLocalLimitWeight, originalLocalLimitRawWeight, hnn]
        simp [hz]
    rw [this, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.mul_sum]
  have hmod_eq : modelExpectR q m (fun ξ => (modelSum q m ξ) ^ k) =
      ∑ f : Fin k → J, ∑ b : Fin k → Fin q,
        (∏ i : Fin k, centeredDigit q (b i)) *
          modelExpectR q m (fun ξ => ∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0) := by
    unfold modelExpectR
    simp_rw [hpow_model]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.mul_sum]; ring
  rw [hact_eq, hmod_eq, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  -- Bound each (f, b) term
  have hpair (f : Fin k → J) (b : Fin k → Fin q) :
      |((∏ i : Fin k, centeredDigit q (b i)) *
          lltClassExpectR P N primeStarts d M aProg r
            (fun n => ∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0)) -
        lltClassMass P N primeStarts d M aProg r *
          ((∏ i : Fin k, centeredDigit q (b i)) *
            modelExpectR q m (fun ξ => ∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0))| ≤
        (q : ℝ) ^ k * Real.exp (-c * (lltWidth q g N : ℝ)) := by
    have hcoeff_le : |∏ i : Fin k, centeredDigit q (b i)| ≤ (q : ℝ) ^ k := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin k, |centeredDigit q (b i)|
          ≤ ∏ _i : Fin k, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun i _ => abs_centeredDigit_le q (b i))
        _ = (q : ℝ) ^ k := by simp
    have hrew :
        (∏ i : Fin k, centeredDigit q (b i)) *
          lltClassExpectR P N primeStarts d M aProg r
            (fun n => ∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) -
        lltClassMass P N primeStarts d M aProg r *
          ((∏ i : Fin k, centeredDigit q (b i)) *
            modelExpectR q m (fun ξ => ∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0)) =
        (∏ i : Fin k, centeredDigit q (b i)) *
          (lltClassExpectR P N primeStarts d M aProg r
            (fun n => ∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) -
           lltClassMass P N primeStarts d M aProg r *
            modelExpectR q m (fun ξ => ∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0)) := by ring
    rw [hrew, abs_mul]
    by_cases hcons : ∀ i₁ i₂ : Fin k, f i₁ = f i₂ → b i₁ = b i₂
    · let S : Finset ℕ := Finset.univ.image (fun i : Fin k => (f i).val)
      have hS_sub : S ⊆ J := by
        intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact (f i).property
      have hS_card : (S.card : ℝ) ≤ (Real.log (lltLength q g N)) ^ 2 := by
        have h1 : S.card ≤ k := (Finset.card_image_le).trans_eq (by simp)
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans hk
      let bFun : ℕ → Fin q := fun j =>
        if h : ∃ i : Fin k, (f i).val = j then b h.choose else ⟨0, by omega⟩
      have hbFun (i : Fin k) : bFun (f i).val = b i := by
        have hex : ∃ i' : Fin k, (f i').val = (f i).val := ⟨i, rfl⟩
        dsimp [bFun]; rw [dite_eq_left hex]
        exact hcons hex.choose i (Subtype.ext hex.choose_spec)
      have hind_act (n : ℕ) :
          (∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) =
          ∏ j ∈ S, if polyDigit q P j n = (bFun j).val then (1 : ℝ) else 0 := by
        by_cases hall : ∀ i : Fin k, polyDigit q P (f i).val n = (b i).val
        · have hl : (∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun i _ => ite_eq_left (hall i)
          have hr : (∏ j ∈ S, if polyDigit q P j n = (bFun j).val then (1 : ℝ) else 0) = 1 := by
            apply Finset.prod_eq_one; intro j hj
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
            exact ite_eq_left (by rw [hbFun i]; exact hall i)
          rw [hl, hr]
        · push Not at hall; obtain ⟨i, hi⟩ := hall
          have hl : (∏ i' : Fin k, if polyDigit q P (f i').val n = (b i').val then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
          have hr : (∏ j ∈ S, if polyDigit q P j n = (bFun j).val then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              (ite_eq_right (by rw [hbFun i]; exact hi))
          rw [hl, hr]
      have hmod_val :
          modelExpectR q m (fun ξ => ∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0) =
            ((q : ℝ)⁻¹) ^ S.card := by
        let Sidx : Finset (Fin m) := Finset.univ.image (fun i : Fin k => eJ.symm (f i))
        have hSidx_card : Sidx.card = S.card := by
          dsimp [Sidx, S]
          have hinj : Function.Injective (fun u : Fin m => (eJ u).val) :=
            fun x y h => eJ.injective (Subtype.ext h)
          rw [← Finset.card_image_of_injective Sidx hinj]
          congr 1; ext j; simp only [Sidx, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by simp⟩
          · rintro ⟨i, rfl⟩; exact ⟨eJ.symm (f i), ⟨i, rfl⟩, by simp⟩
        have hind_mod (ξ : Fin m → Fin q) :
            (∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0) =
            ∏ u : Fin m, if u ∈ Sidx then (if ξ u = bFun (eJ u).val then (1 : ℝ) else 0) else 1 := by
          by_cases hall : ∀ i : Fin k, ξ (eJ.symm (f i)) = b i
          · have hl : (∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0) = 1 :=
              Finset.prod_eq_one fun i _ => ite_eq_left (hall i)
            have hr : (∏ u : Fin m, if u ∈ Sidx then (if ξ u = bFun (eJ u).val then (1 : ℝ) else 0) else 1) = 1 := by
              apply Finset.prod_eq_one; intro u _
              by_cases hu : u ∈ Sidx
              · rw [ite_eq_left hu]
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
                exact ite_eq_left (by rw [eJ.apply_symm_apply, hbFun i, hall i])
              · rw [ite_eq_right hu]
            rw [hl, hr]
          · push Not at hall; obtain ⟨i, hi⟩ := hall
            have hl : (∏ i' : Fin k, if ξ (eJ.symm (f i')) = b i' then (1 : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
            have hr : (∏ u : Fin m, if u ∈ Sidx then (if ξ u = bFun (eJ u).val then (1 : ℝ) else 0) else 1) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (eJ.symm (f i))) (by
                rw [ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
                exact ite_eq_right (by simp [hbFun i, hi]))
            rw [hl, hr]
        unfold modelExpectR
        simp_rw [hind_mod]
        rw [← Fintype.prod_sum (fun (u : Fin m) (d0 : Fin q) =>
          if u ∈ Sidx then (if d0 = bFun (eJ u).val then (1 : ℝ) else 0) else 1)]
        have hfac (u : Fin m) :
            (∑ d0 : Fin q, if u ∈ Sidx then (if d0 = bFun (eJ u).val then (1 : ℝ) else 0) else 1) =
              if u ∈ Sidx then 1 else (q : ℝ) := by
          split_ifs with hu <;> simp
        simp_rw [hfac]
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        have hcompl : (Finset.univ.filter (fun u : Fin m => u ∉ Sidx)).card = m - Sidx.card := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (p := fun u => u ∈ Sidx)
          have h1 : Finset.univ.filter (fun u : Fin m => u ∈ Sidx) = Sidx := by ext u; simp
          rw [h1, Finset.card_univ, Fintype.card_fin] at this
          omega
        rw [hcompl, hSidx_card]
        have hSle : S.card ≤ m := by
          have : S.card = Sidx.card := hSidx_card.symm
          rw [this]; exact (Finset.card_le_univ Sidx).trans_eq (Fintype.card_fin m)
        rw [show (q : ℝ) ^ m = (q : ℝ) ^ S.card * (q : ℝ) ^ (m - S.card) by
          rw [← pow_add, Nat.add_sub_of_le hSle]]
        have hqpow_ne : (q : ℝ) ^ (m - S.card) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega))
        have hqS_ne : (q : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega))
        rw [inv_pow]
        field_simp [hqpow_ne, hqS_ne]
      simp_rw [hind_act]
      rw [hmod_val]
      exact mul_le_mul hcoeff_le (hsd r S hS_sub hS_card bFun) (abs_nonneg _) (by positivity)
    · push Not at hcons
      obtain ⟨i₁, i₂, hfeq, hbne⟩ := hcons
      have hact0 (n : ℕ) : (∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) = 0 := by
        by_cases h1 : polyDigit q P (f i₁).val n = (b i₁).val
        · apply Finset.prod_eq_zero (Finset.mem_univ i₂)
          rw [ite_eq_right]; intro h2; rw [← hfeq] at h2; exact hbne (Fin.ext (h1.symm.trans h2))
        · exact Finset.prod_eq_zero (Finset.mem_univ i₁) (ite_eq_right h1)
      have hmod0 (ξ : Fin m → Fin q) : (∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0) = 0 := by
        by_cases h1 : ξ (eJ.symm (f i₁)) = b i₁
        · apply Finset.prod_eq_zero (Finset.mem_univ i₂)
          rw [ite_eq_right]; intro h2; rw [← hfeq] at h2; exact hbne (h1.symm.trans h2)
        · exact Finset.prod_eq_zero (Finset.mem_univ i₁) (ite_eq_right h1)
      simp_rw [hact0, hmod0]
      simp only [lltClassExpectR, modelExpectR, mul_zero, Finset.sum_const_zero, sub_self, abs_zero]
      positivity
  let pairTerm (f : Fin k → J) (b : Fin k → Fin q) : ℝ :=
    (∏ i : Fin k, centeredDigit q (b i)) *
      lltClassExpectR P N primeStarts d M aProg r
        (fun n => ∏ i : Fin k, if polyDigit q P (f i).val n = (b i).val then (1 : ℝ) else 0) -
    lltClassMass P N primeStarts d M aProg r *
      ((∏ i : Fin k, centeredDigit q (b i)) *
        modelExpectR q m (fun ξ => ∏ i : Fin k, if ξ (eJ.symm (f i)) = b i then (1 : ℝ) else 0))
  simp_rw [← Finset.sum_sub_distrib]
  change |∑ f : Fin k → J, ∑ b : Fin k → Fin q, pairTerm f b| ≤ _
  calc |∑ f : Fin k → J, ∑ b : Fin k → Fin q, pairTerm f b|
      ≤ ∑ f : Fin k → J, |∑ b : Fin k → Fin q, pairTerm f b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f : Fin k → J, ∑ _b : Fin k → Fin q, (q : ℝ) ^ k * Real.exp (-c * (lltWidth q g N : ℝ)) :=
        Finset.sum_le_sum fun f _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hpair f b)
    _ = ((m : ℝ) ^ k) * ((q : ℝ) ^ k) * ((q : ℝ) ^ k * Real.exp (-c * (lltWidth q g N : ℝ))) := by
        simp [Finset.sum_const, Fintype.card_pi, nsmul_eq_mul]; ring
    _ = ((q : ℝ) ^ 2 * (m : ℝ)) ^ k * Real.exp (-c * (lltWidth q g N : ℝ)) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]; ring
    _ ≤ ((q : ℝ) ^ 2 * lltLength q g N) ^ k * Real.exp (-c * (lltWidth q g N : ℝ)) := by
        gcongr

/-- Paper: `b:local-limit-near-zero` (`appendices/integer-laws.tex`). Uniform
characteristic-function asymptotic near each inactive frequency: for every fixed `C₁ > 0`, there is
`C > 0` such that eventually for all `r : ZMod M` and all `|t| ≤ C₁ * √(log L / L)`,
`‖ν_r(e(t s_q(P))) - m_r e(t μ_q L) exp(-2π² v_q t² L)‖ ≤ C * (|t| * w + L^(-3))`. -/
theorem near_zero_char_estimate {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (d M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hdM : d ∣ M) (aProg : ℤ) (primeStarts : Bool)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ (r : ZMod M) (t : ℝ),
          |t| ≤ lltNearZeroWidth q P.natDegree N C₁ →
          ‖lltClassExpect P N primeStarts d M aProg r
              (fun n => e (t * (Targets.floorDigitSum q P.eval n : ℝ))) -
            ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
              e (t * muQ q * lltLength q P.natDegree N) *
              Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 *
                lltLength q P.natDegree N) : ℝ) : ℂ)‖ ≤
            C * ((|t| * (lltWidth q P.natDegree N : ℝ)) +
              (lltLength q P.natDegree N) ^ (-3 : ℝ)) := by
  let g := P.natDegree
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  obtain ⟨cm, hcm_pos, hmom_ev⟩ := llt_moment_comparison hq P hg hlead hInt d M hd hM hdM aProg primeStarts
  let CP : ℝ := 1 + ∑ i ∈ Finset.range (g + 1), |P.coeff i|
  have hCP_ge1 : 1 ≤ CP := by
    dsimp [CP]
    linarith [Finset.sum_nonneg (s := Finset.range (g + 1)) (fun i _ => abs_nonneg (P.coeff i))]
  let KP : ℕ := Nat.ceil (Real.log CP / Real.log (q : ℝ)) + 1
  let C₂ : ℝ := max 4 (32 * Real.pi ^ 2 * Real.exp 1 * (q : ℝ) ^ 2 * C₁ ^ 2)
  have hC₂_ge4 : 4 ≤ C₂ := le_max_left _ _
  let C_trunc : ℝ := 2 * Real.pi * (q : ℝ) * (2 + (KP : ℝ))
  let C_char : ℝ := 6 * Real.pi * (q : ℝ) + 6 * Real.pi ^ 2 * (q : ℝ) ^ 2 + (2 * Real.pi * (q : ℝ)) ^ 4
  let C_tot : ℝ := C_trunc + C_char + 8
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot, C_trunc, C_char]; positivity
  have hL_ev : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧
      1 ≤ lltWidth q g N ∧
      Real.exp (2 * C₂ + 2) ≤ lltLength q g N ∧
      (2 * lltWidth q g N + 1 : ℝ) ≤ lltLength q g N / 2 ∧
      (2 * (Nat.ceil (C₂ * Real.log (lltLength q g N)) : ℝ)) *
        Real.log ((q : ℝ) ^ 2 * lltLength q g N) + 3 * Real.log (lltLength q g N) + 2 ≤
          cm * (lltWidth q g N : ℝ) ∧
      lltNearZeroWidth q g N C₁ ≤ min 1 (1 / (2 * Real.pi)) ∧
      C₁ ^ 3 * (Real.log (lltLength q g N)) ^ (3 / 2 : ℝ) ≤ Real.sqrt (lltLength q g N) := by
    have hL := tendsto_lltLength_atTop (g := g) hq (by omega)
    have hlogL := Real.tendsto_log_atTop.comp hL
    have h1 := eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, 1 ≤ lltWidth q g N := by
      filter_upwards [(tendsto_lltWidth_atTop (g := g) hq (by omega)).eventually (eventually_ge_atTop (1 : ℝ))] with N h
      exact_mod_cast h
    have h3 := hL.eventually (eventually_ge_atTop (Real.exp (2 * C₂ + 2)))
    have h4 : ∀ᶠ N : ℕ in atTop, (2 * lltWidth q g N + 1 : ℝ) ≤ lltLength q g N / 2 := by
      have hsmall : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (nhds 0) := by
        have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero.pow 3
        simp only [zero_pow (by omega : 3 ≠ 0)] at ht
        refine ht.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx.le]; norm_num
      filter_upwards [(hsmall.comp hL).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
        hL.eventually (eventually_ge_atTop (12 : ℝ))] with N hs hL12
      have hLpos : 0 < lltLength q g N := by linarith
      have hw_le : (lltWidth q g N : ℝ) ≤ Real.log (lltLength q g N) ^ 3 + 1 :=
        (Nat.ceil_lt_add_one (pow_nonneg (Real.log_nonneg (by linarith)) 3)).le
      have : Real.log (lltLength q g N) ^ 3 ≤ lltLength q g N / 8 := by
        have := (div_le_iff₀ hLpos).mp hs.le; linarith
      linarith
    have h5 : ∀ᶠ N : ℕ in atTop,
        (2 * (Nat.ceil (C₂ * Real.log (lltLength q g N)) : ℝ)) *
          Real.log ((q : ℝ) ^ 2 * lltLength q g N) + 3 * Real.log (lltLength q g N) + 2 ≤
            cm * (lltWidth q g N : ℝ) := by
      have hu_ev := hlogL.eventually
        (eventually_ge_atTop (max 2 (max (2 * Real.log (q : ℝ) + 1)
          ((8 * C₂ + 20) / cm))))
      filter_upwards [hu_ev, h2, hL.eventually (eventually_ge_atTop (1 : ℝ))] with N hu hw1 hL1
      set u := Real.log (lltLength q g N)
      set w := (lltWidth q g N : ℝ)
      have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
      have huq : 2 * Real.log (q : ℝ) + 1 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
      have huC : (8 * C₂ + 20) / cm ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
      have hceil_le : (Nat.ceil (C₂ * u) : ℝ) ≤ C₂ * u + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hlog_q2L : Real.log ((q : ℝ) ^ 2 * lltLength q g N) ≤ 2 * u := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
        push_cast; linarith
      have hw_ge : u ^ 3 ≤ w := Nat.le_ceil _
      have hLpos_u : (0 : ℝ) ≤ Real.log ((q : ℝ) ^ 2 * lltLength q g N) :=
        Real.log_nonneg (by nlinarith)
      calc (2 * (Nat.ceil (C₂ * u) : ℝ)) * Real.log ((q : ℝ) ^ 2 * lltLength q g N) + 3 * u + 2
          ≤ (2 * (C₂ * u + 1)) * (2 * u) + 3 * u + 2 := by nlinarith
        _ ≤ (8 * C₂ + 20) * u ^ 2 := by nlinarith
        _ ≤ (cm * u) * u ^ 2 := by
            have := (div_le_iff₀ hcm_pos).mp huC; nlinarith [sq_nonneg u]
        _ = cm * u ^ 3 := by ring
        _ ≤ cm * w := mul_le_mul_of_nonneg_left hw_ge hcm_pos.le
    have h6 : ∀ᶠ N : ℕ in atTop, lltNearZeroWidth q g N C₁ ≤ min 1 (1 / (2 * Real.pi)) := by
      have ht : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.congr
          (fun x => by simp)
      have hsq := (Real.continuous_sqrt.tendsto 0).comp (ht.comp hL)
      simp only [Real.sqrt_zero] at hsq
      have hmul := hsq.const_mul C₁
      simp only [mul_zero] at hmul
      exact hmul.eventually (ge_mem_nhds (lt_min one_pos (show (0 : ℝ) < 1 / (2 * Real.pi) by positivity)))
    have h7 : ∀ᶠ N : ℕ in atTop,
        C₁ ^ 3 * (Real.log (lltLength q g N)) ^ (3 / 2 : ℝ) ≤ Real.sqrt (lltLength q g N) := by
      have ht : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
      have h3 := (ht.comp hL).eventually (gt_mem_nhds (by
        positivity : 0 < (C₁ ^ 3) ^ (-2 / 3 : ℝ)))
      filter_upwards [h3, hL.eventually (eventually_ge_atTop (Real.exp 1))] with N hN hLe
      have hLpos : 0 < lltLength q g N := lt_of_lt_of_le (Real.exp_pos 1) hLe
      have hu_nn : 0 ≤ Real.log (lltLength q g N) :=
        Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hpow : (Real.log (lltLength q g N) / (lltLength q g N) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
          ((C₁ ^ 3) ^ (-2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hN.le (by norm_num)
      rw [Real.div_rpow hu_nn (by positivity), ← Real.rpow_mul hLpos.le,
        ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      have hinv : (C₁ ^ 3) ^ (-1 : ℝ) = 1 / C₁ ^ 3 := by rw [Real.rpow_neg_one, one_div]
      rw [hinv, div_le_div_iff₀ (by positivity) (by positivity)] at hpow
      rw [Real.sqrt_eq_rpow]
      nlinarith
    exact h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7)))))
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  filter_upwards [hmom_ev, hL_ev] with N hmom ⟨hN2, hw1, hLexp, hJ_big, hmom_abs, hT0_small, hT0_pow⟩
  intro r t ht
  set w := lltWidth q g N
  set L := lltLength q g N
  set J := lltDigitWindow q g N
  set m := J.card
  have hw_r1 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hL_ge2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ Real.exp (2 * C₂ + 2) := by
      linarith [Real.add_one_le_exp (2 * C₂ + 2)]
    linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_ge : 2 * C₂ + 2 ≤ Real.log L := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLexp
  have hlogL_ge1 : 1 ≤ Real.log L := by linarith
  have hT0_pos : 0 ≤ lltNearZeroWidth q g N C₁ := by unfold lltNearZeroWidth; positivity
  have ht_le1 : |t| ≤ 1 := ht.trans (hT0_small.trans (min_le_left _ _))
  have ht_le_inv2pi : |t| ≤ 1 / (2 * Real.pi) := ht.trans (hT0_small.trans (min_le_right _ _))
  -- Bounds on m = |J|
  have hm_bounds : L - 2 * (w : ℝ) - 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ L := by
    have hfl_lt : L - 1 < (Nat.floor L : ℝ) := by have := Nat.lt_floor_add_one L; linarith
    have hfl_le : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hL_pos.le
    have hw_le_fl : 2 * w ≤ Nat.floor L := by
      have : (2 * w : ℝ) ≤ (Nat.floor L : ℝ) := by linarith
      exact_mod_cast this
    have hm_eq : m = Nat.floor L + 1 - 2 * w := by
      change (Finset.Icc w (Nat.floor L - w)).card = _
      rw [Nat.card_Icc]; omega
    constructor
    · have : (m : ℝ) = (Nat.floor L : ℝ) + 1 - 2 * (w : ℝ) := by
        rw [hm_eq, Nat.cast_sub (by omega : 2 * w ≤ Nat.floor L + 1)]; push_cast; ring
      linarith
    · have : m ≤ Nat.floor L := by omega
      exact (Nat.cast_le.mpr this).trans hfl_le
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith [hm_bounds.1, hJ_big]
    exact_mod_cast this
  have hm_sub_L : |(m : ℝ) - L| ≤ 3 * (w : ℝ) := by
    rw [abs_le]; constructor <;> linarith [hm_bounds.1, hm_bounds.2, hw_r1]
  -- Step 1: discard digits outside J
  have hstep1 :
      ‖lltClassExpect P N primeStarts d M aProg r
          (fun n => e (t * (Targets.floorDigitSum q P.eval n : ℝ))) -
        lltClassExpect P N primeStarts d M aProg r
          (fun n => e (t * lltMiddleDigitSum q g N P n))‖ ≤
        C_trunc * (|t| * (w : ℝ)) := by
    have hlin : lltClassExpect P N primeStarts d M aProg r
          (fun n => e (t * (Targets.floorDigitSum q P.eval n : ℝ))) -
        lltClassExpect P N primeStarts d M aProg r
          (fun n => e (t * lltMiddleDigitSum q g N P n)) =
        lltClassExpect P N primeStarts d M aProg r
          (fun n => e (t * (Targets.floorDigitSum q P.eval n : ℝ)) -
            e (t * lltMiddleDigitSum q g N P n)) := by
      unfold lltClassExpect; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hlin]
    refine norm_lltClassExpect_le_const P N primeStarts d M aProg r _ _ (by dsimp [C_trunc]; positivity) ?_
    intro n hnI hnn
    have htop : (Int.floor (P.eval (n : ℝ))).toNat < q ^ (Nat.floor L + KP) := by
      have hle := poly_eval_le_const_mul_pow P (by omega : 1 ≤ N) (Finset.mem_Icc.mp hnI).2
      have hqL : (N : ℝ) ^ g = (q : ℝ) ^ L := (q_rpow_lltLength hq (by omega)).symm
      have hCP_le : CP ≤ (q : ℝ) ^ (KP : ℝ) := by
        rw [Real.rpow_natCast]
        have h1 : Real.log CP / Real.log (q : ℝ) ≤ (KP : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp [KP]; push_cast; linarith)
        have h2 : Real.log CP ≤ (KP : ℝ) * Real.log (q : ℝ) := (div_le_iff₀ hlogq).mp h1
        have := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (by linarith), show (KP : ℝ) * Real.log (q : ℝ) =
          Real.log (q : ℝ) * (KP : ℝ) by ring, ← Real.rpow_def_of_pos hqPos,
          Real.rpow_natCast] at this
        exact this
      have hlt : P.eval (n : ℝ) < (q : ℝ) ^ (Nat.floor L + KP) := by
        have hfl_lt : L < (Nat.floor L : ℝ) + 1 := Nat.lt_floor_add_one L
        have hKP1 : Real.log CP / Real.log (q : ℝ) + 1 ≤ (KP : ℝ) := by
          dsimp [KP]; push_cast; linarith [Nat.le_ceil (Real.log CP / Real.log (q : ℝ))]
        have hCP_lt : CP * (q : ℝ) ^ L < (q : ℝ) ^ (Nat.floor L + KP) := by
          have hlog_lhs : Real.log (CP * (q : ℝ) ^ L) = Real.log CP + L * Real.log (q : ℝ) := by
            rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hqPos]
          have hlog_rhs : Real.log ((q : ℝ) ^ (Nat.floor L + KP)) =
              ((Nat.floor L : ℝ) + (KP : ℝ)) * Real.log (q : ℝ) := by
            rw [Real.log_pow]; push_cast; rfl
          have hlt_log : Real.log (CP * (q : ℝ) ^ L) < Real.log ((q : ℝ) ^ (Nat.floor L + KP)) := by
            rw [hlog_lhs, hlog_rhs]
            have := (div_le_iff₀ hlogq).mp (show Real.log CP / Real.log (q : ℝ) ≤ (KP : ℝ) - 1 by linarith)
            nlinarith
          by_contra hge; push Not at hge
          have := Real.log_le_log (by positivity) hge
          linarith
        calc P.eval (n : ℝ) ≤ CP * (N : ℝ) ^ g := hle
          _ = CP * (q : ℝ) ^ L := by rw [hqL]
          _ < (q : ℝ) ^ (Nat.floor L + KP) := hCP_lt
      have hf_eq : ((Int.floor (P.eval (n : ℝ))).toNat : ℝ) ≤ P.eval (n : ℝ) := by
        have h1 : ((Int.floor (P.eval (n : ℝ))).toNat : ℤ) = Int.floor (P.eval (n : ℝ)) :=
          Int.toNat_of_nonneg hnn
        have h2 : (Int.floor (P.eval (n : ℝ)) : ℝ) ≤ P.eval (n : ℝ) := Int.floor_le _
        have : ((Int.floor (P.eval (n : ℝ))).toNat : ℝ) = (Int.floor (P.eval (n : ℝ)) : ℝ) := by
          exact_mod_cast h1
        linarith
      exact_mod_cast (hf_eq.trans_lt hlt)
    have hds_eq : (Targets.floorDigitSum q P.eval n : ℝ) =
        ∑ j ∈ Finset.range (Nat.floor L + KP), (polyDigit q P j n : ℝ) := by
      have hnat_sum (K y : ℕ) (hy : y < q ^ K) :
          digitSum q y = ∑ j ∈ Finset.range K, (y / q ^ j) % q := by
        induction K generalizing y with
        | zero => simp at hy; subst hy; simp [digitSum]
        | succ K ih =>
          rw [Finset.sum_range_succ']
          simp only [pow_zero, Nat.div_one]
          have hdiv_lt : y / q < q ^ K := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hy
          have hstep : digitSum q y = y % q + digitSum q (y / q) := by
            by_cases hy0 : y = 0
            · simp [hy0]
            · simp [digitSum, Nat.digits_eq_cons_digits_div (by omega : 1 < q) hy0]
          rw [hstep, ih (y / q) hdiv_lt, add_comm]
          congr 1
          apply Finset.sum_congr rfl; intro j _
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
      unfold Targets.floorDigitSum polyDigit
      exact_mod_cast hnat_sum (Nat.floor L + KP) (Int.floor (P.eval (n : ℝ))).toNat htop
    have hJ_sub : J ⊆ Finset.range (Nat.floor L + KP) := by
      intro j hj
      have hj_le : j ≤ Nat.floor L - w := (Finset.mem_Icc.mp hj).2
      simp only [Finset.mem_range]; dsimp [KP]; omega
    have hdiff_sum : |(Targets.floorDigitSum q P.eval n : ℝ) - lltMiddleDigitSum q g N P n| ≤
        (q : ℝ) * (2 + (KP : ℝ)) * (w : ℝ) := by
      rw [hds_eq, lltMiddleDigitSum, ← Finset.sum_sdiff_eq_sub hJ_sub,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
      have hcard_sd : ((Finset.range (Nat.floor L + KP) \ J).card : ℝ) ≤ (2 + (KP : ℝ)) * (w : ℝ) := by
        have hc : (Finset.range (Nat.floor L + KP) \ J).card = Nat.floor L + KP - m := by
          rw [Finset.card_sdiff_of_subset hJ_sub, Finset.card_range]
        have hfl_le : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hL_pos.le
        have hnat : (Nat.floor L + KP - m : ℕ) ≤ 2 * w + KP := by
          have : Nat.floor L + 1 - 2 * w = m := by
            change _ = (Finset.Icc w (Nat.floor L - w)).card
            rw [Nat.card_Icc]; omega
          omega
        have : ((Nat.floor L + KP - m : ℕ) : ℝ) ≤ (2 * (w : ℝ) + (KP : ℝ)) := by exact_mod_cast hnat
        rw [hc]; nlinarith
      calc ∑ j ∈ Finset.range (Nat.floor L + KP) \ J, (polyDigit q P j n : ℝ)
          ≤ ∑ _j ∈ Finset.range (Nat.floor L + KP) \ J, (q : ℝ) :=
            Finset.sum_le_sum fun j _ => by exact_mod_cast (Nat.mod_lt _ (by omega)).le
        _ = ((Finset.range (Nat.floor L + KP) \ J).card : ℝ) * (q : ℝ) := by simp
        _ ≤ ((2 + (KP : ℝ)) * (w : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right hcard_sd hqPos.le
        _ = _ := by ring
    calc ‖e (t * (Targets.floorDigitSum q P.eval n : ℝ)) - e (t * lltMiddleDigitSum q g N P n)‖
        ≤ 2 * Real.pi * |t * (Targets.floorDigitSum q P.eval n : ℝ) -
            t * lltMiddleDigitSum q g N P n| := norm_e_sub_e_le _ _
      _ = 2 * Real.pi * |t| * |(Targets.floorDigitSum q P.eval n : ℝ) - lltMiddleDigitSum q g N P n| := by
          rw [← mul_sub, abs_mul]; ring
      _ ≤ 2 * Real.pi * |t| * ((q : ℝ) * (2 + (KP : ℝ)) * (w : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_sum (by positivity)
      _ = C_trunc * (|t| * (w : ℝ)) := by dsimp [C_trunc]; ring
  -- Step 2: Taylor comparison of ν_r(e(t W)) and m_r * E[e(t W*)]
  let rExp : ℕ := Nat.ceil (C₂ * Real.log L)
  let K : ℕ := 2 * rExp
  have hrExp_ge1 : 1 ≤ rExp := Nat.one_le_iff_ne_zero.mpr (by
    intro hz; have hce := Nat.le_ceil (C₂ * Real.log L); dsimp [rExp] at hz; rw [hz] at hce; norm_cast at hce
    have hpos : 0 < C₂ * Real.log L := mul_pos (by linarith only [hC₂_ge4]) (by linarith only [hlogL_ge1])
    linarith only [hce, hpos])
  have hK_le : (K : ℝ) ≤ (Real.log L) ^ 2 := by
    have hr_le : (rExp : ℝ) ≤ C₂ * Real.log L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : (K : ℝ) ≤ (2 * C₂ + 2) * Real.log L := by
      have hK' : (K : ℝ) ≤ 2 * (C₂ * Real.log L + 1) := by dsimp [K]; push_cast; linarith only [hr_le]
      linarith only [hK', hlogL_ge1]
    have h2 : (2 * C₂ + 2) * Real.log L ≤ Real.log L * Real.log L :=
      mul_le_mul_of_nonneg_right hlogL_ge (by linarith only [hlogL_ge1])
    exact h1.trans (by simpa [sq] using h2)
  have hstep2 :
      ‖lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltCenteredMiddleSum q g N P n)) -
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          modelExpect q m (fun ξ => e (t * modelSum q m ξ))‖ ≤
        8 * L ^ (-3 : ℝ) := by
    let tay (k : ℕ) : ℂ := (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)
    let actT := ∑ k ∈ Finset.range K, tay k *
      lltClassExpect P N primeStarts d M aProg r (fun n => ((lltCenteredMiddleSum q g N P n : ℝ) : ℂ) ^ k)
    let modT := ∑ k ∈ Finset.range K, tay k *
      ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
        modelExpect q m (fun ξ => ((modelSum q m ξ : ℝ) : ℂ) ^ k)
    have htay_norm (k : ℕ) : ‖tay k‖ = (2 * Real.pi * |t|) ^ k / (k.factorial : ℝ) := by
      dsimp [tay]
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hpow_cexp (x : ℝ) :
        ∑ k ∈ Finset.range K, tay k * (x : ℂ) ^ k =
          ∑ k ∈ Finset.range K, (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) := by
      apply Finset.sum_congr rfl; intro k _; dsimp [tay]; push_cast; rw [mul_pow, mul_pow]; ring
    have hmod_rem : (2 * Real.pi * |t|) ^ K / (K.factorial : ℝ) *
        modelExpectR q m (fun ξ => (modelSum q m ξ) ^ K) ≤ 2 * L ^ (-3 : ℝ) := by
      have hev := modelSum_even_moment_le hq hm_ge1 hrExp_ge1
      have ht2 : t ^ 2 ≤ C₁ ^ 2 * Real.log L / L := by
        have hsq := pow_le_pow_left₀ (abs_nonneg t) ht 2
        rw [sq_abs] at hsq
        dsimp [lltNearZeroWidth] at hsq
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hL_pos.le)] at hsq
        simpa [mul_div_assoc] using hsq
      have hratio : Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ) / (2 * (rExp : ℝ)) * (2 * Real.pi * |t|) ^ 2 ≤ 1 / 4 := by
        have hr_ge : C₂ * Real.log L ≤ (rExp : ℝ) := Nat.le_ceil _
        have hnum : (2 * Real.pi * |t|) ^ 2 * (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ)) ≤
            4 * Real.pi ^ 2 * Real.exp 1 * (q : ℝ) ^ 2 * C₁ ^ 2 * Real.log L := by
          rw [mul_pow, sq_abs]
          have htm : t ^ 2 * (m : ℝ) ≤ C₁ ^ 2 * Real.log L := by
            have := mul_le_mul ht2 hm_bounds.2 (Nat.cast_nonneg m) (by positivity)
            rwa [div_mul_cancel₀ _ hL_pos.ne'] at this
          calc (2 * Real.pi) ^ 2 * t ^ 2 * (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ))
              = (4 * Real.pi ^ 2 * Real.exp 1 * (q : ℝ) ^ 2) * (t ^ 2 * (m : ℝ)) := by ring
            _ ≤ (4 * Real.pi ^ 2 * Real.exp 1 * (q : ℝ) ^ 2) * (C₁ ^ 2 * Real.log L) :=
                mul_le_mul_of_nonneg_left htm (by positivity)
            _ = _ := by ring
        have hC2 : 32 * Real.pi ^ 2 * Real.exp 1 * (q : ℝ) ^ 2 * C₁ ^ 2 ≤ C₂ := le_max_right _ _
        calc _ = (2 * Real.pi * |t|) ^ 2 * (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ)) / (2 * (rExp : ℝ)) := by ring
          _ ≤ (4 * Real.pi ^ 2 * Real.exp 1 * (q : ℝ) ^ 2 * C₁ ^ 2 * Real.log L) /
                (2 * (C₂ * Real.log L)) :=
              div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
          _ = (2 * Real.pi ^ 2 * Real.exp 1 * (q : ℝ) ^ 2 * C₁ ^ 2) / C₂ := by
              field_simp [(by linarith : Real.log L ≠ 0), (by linarith : C₂ ≠ 0)]; ring
          _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h4pow : (1 / 4 : ℝ) ^ rExp ≤ L ^ (-3 : ℝ) := by
        have hr4 : 4 * Real.log L ≤ (rExp : ℝ) :=
          (mul_le_mul_of_nonneg_right hC₂_ge4 (by linarith only [hlogL_ge1])).trans (Nat.le_ceil _)
        have hlog4 : 1 ≤ Real.log 4 := by
          have h1 : Real.exp 1 ≤ 4 :=
            (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
              (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
        rw [show (1 / 4 : ℝ) ^ rExp = Real.exp (-(rExp : ℝ) * Real.log 4) by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]; congr 1; ring,
          Real.rpow_def_of_pos hL_pos]
        apply Real.exp_le_exp.mpr
        have hmul : (rExp : ℝ) ≤ (rExp : ℝ) * Real.log 4 :=
          le_mul_of_one_le_right (Nat.cast_nonneg rExp) hlog4
        linarith only [hmul, hr4, hlogL_ge1]
      calc (2 * Real.pi * |t|) ^ K / (K.factorial : ℝ) *
              modelExpectR q m (fun ξ => (modelSum q m ξ) ^ K)
          = (2 * Real.pi * |t|) ^ (2 * rExp) *
              (modelExpectR q m (fun ξ => (modelSum q m ξ) ^ (2 * rExp)) / ((2 * rExp).factorial : ℝ)) := by
            dsimp [K]; ring
        _ ≤ (2 * Real.pi * |t|) ^ (2 * rExp) *
              (2 * (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ) / (2 * (rExp : ℝ))) ^ rExp) :=
            mul_le_mul_of_nonneg_left hev (by positivity)
        _ = 2 * (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ) / (2 * (rExp : ℝ)) * (2 * Real.pi * |t|) ^ 2) ^ rExp := by
            rw [pow_mul, mul_pow (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ) / (2 * (rExp : ℝ)))]; ring
        _ ≤ 2 * (1 / 4 : ℝ) ^ rExp :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio rExp) (by norm_num)
        _ ≤ 2 * L ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left h4pow (by norm_num)
    have hmom_err (k : ℕ) (hk : k ≤ K) :
        ((q : ℝ) ^ 2 * L) ^ k * Real.exp (-cm * (w : ℝ)) ≤ L ^ (-3 : ℝ) / 3 := by
      have h1 : ((q : ℝ) ^ 2 * L) ^ k ≤ ((q : ℝ) ^ 2 * L) ^ K := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        have hbase : (1 : ℝ) ≤ (q : ℝ) ^ 2 * L :=
          (by norm_num : (1 : ℝ) ≤ 1 * 2).trans (mul_le_mul (one_le_pow₀ hq1) hL_ge2 (by norm_num) (by positivity))
        exact pow_le_pow_right₀ hbase hk
      have h2 : ((q : ℝ) ^ 2 * L) ^ K * Real.exp (-cm * (w : ℝ)) ≤
          Real.exp (-3 * Real.log L - 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hK_eq : (K : ℝ) = 2 * (Nat.ceil (C₂ * Real.log L) : ℝ) := by dsimp [K, rExp]; push_cast; ring
        rw [hK_eq]
        linarith [hmom_abs]
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans ?_)
      have hL3 : Real.exp (-3 * Real.log L) = L ^ (-3 : ℝ) := by
        rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
      rw [show -3 * Real.log L - 2 = -3 * Real.log L + (-2) by ring, Real.exp_add, hL3]
      have he2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (by norm_num)
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have he2eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hsq : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 :=
          (by norm_num : (4 : ℝ) = 2 * 2).trans_le (mul_le_mul he1 he1 (by norm_num) (by linarith only [he1]))
        linarith only [he2eq, hsq]
      calc L ^ (-3 : ℝ) * Real.exp (-2)
          ≤ L ^ (-3 : ℝ) * (1 / 3) := mul_le_mul_of_nonneg_left he2 (Real.rpow_pos_of_pos hL_pos _).le
        _ = L ^ (-3 : ℝ) / 3 := by ring
    have hact_approx :
        ‖lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltCenteredMiddleSum q g N P n)) - actT‖ ≤
          2 * L ^ (-3 : ℝ) + L ^ (-3 : ℝ) / 3 := by
      have hrew : lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltCenteredMiddleSum q g N P n)) - actT =
          lltClassExpect P N primeStarts d M aProg r
            (fun n => e (t * lltCenteredMiddleSum q g N P n) -
              ∑ k ∈ Finset.range K, tay k * ((lltCenteredMiddleSum q g N P n : ℝ) : ℂ) ^ k) := by
        unfold actT lltClassExpect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro n _
        rw [mul_sub, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrew]
      have hpt (n : ℕ) :
          ‖e (t * lltCenteredMiddleSum q g N P n) -
            ∑ k ∈ Finset.range K, tay k * ((lltCenteredMiddleSum q g N P n : ℝ) : ℂ) ^ k‖ ≤
            (2 * Real.pi * |t|) ^ K / (K.factorial : ℝ) * (lltCenteredMiddleSum q g N P n) ^ K := by
        rw [hpow_cexp]
        have h := norm_cexp_I_sub_taylor (2 * Real.pi * t * lltCenteredMiddleSum q g N P n) K
        have heq : Complex.exp (((2 * Real.pi * t * lltCenteredMiddleSum q g N P n : ℝ) : ℂ) * Complex.I) =
            e (t * lltCenteredMiddleSum q g N P n) := by
          rw [e_eq_exp]; congr 1; push_cast; ring
        rw [heq] at h
        refine h.trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow,
          show |lltCenteredMiddleSum q g N P n| ^ K = (lltCenteredMiddleSum q g N P n) ^ K from
            Even.pow_abs ⟨rExp, by dsimp [K]; omega⟩ _]
        ring
      have hsum_le :
          ‖lltClassExpect P N primeStarts d M aProg r
              (fun n => e (t * lltCenteredMiddleSum q g N P n) -
                ∑ k ∈ Finset.range K, tay k * ((lltCenteredMiddleSum q g N P n : ℝ) : ℂ) ^ k)‖ ≤
            (2 * Real.pi * |t|) ^ K / (K.factorial : ℝ) *
              lltClassExpectR P N primeStarts d M aProg r (fun n => (lltCenteredMiddleSum q g N P n) ^ K) := by
        unfold lltClassExpect lltClassExpectR
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (originalLocalLimitWeight_nonneg P N primeStarts d aProg n)]
        exact (mul_le_mul_of_nonneg_left (hpt n)
          (originalLocalLimitWeight_nonneg P N primeStarts d aProg n)).trans_eq (by ring)
      have hK_cmp := hmom r K hK_le
      have hK_act : lltClassExpectR P N primeStarts d M aProg r
            (fun n => (lltCenteredMiddleSum q g N P n) ^ K) ≤
          modelExpectR q m (fun ξ => (modelSum q m ξ) ^ K) +
            ((q : ℝ) ^ 2 * L) ^ K * Real.exp (-cm * (w : ℝ)) := by
        have hm1 : lltClassMass P N primeStarts d M aProg r ≤ 1 :=
          (lltClassMass_bounds P N primeStarts d M aProg r).2
        have hEm_nn : 0 ≤ modelExpectR q m (fun ξ => (modelSum q m ξ) ^ K) := by
          unfold modelExpectR
          apply mul_nonneg (by positivity)
          apply Finset.sum_nonneg; intro ξ _
          exact Even.pow_nonneg ⟨rExp, by dsimp [K]; omega⟩ _
        have hprod : lltClassMass P N primeStarts d M aProg r *
            modelExpectR q m (fun ξ => (modelSum q m ξ) ^ K) ≤
            modelExpectR q m (fun ξ => (modelSum q m ξ) ^ K) :=
          mul_le_of_le_one_left hEm_nn hm1
        linarith only [(abs_le.mp hK_cmp).2, hprod]
      have hfac_le1 : (2 * Real.pi * |t|) ^ K / (K.factorial : ℝ) ≤ 1 := by
        have h1 : 2 * Real.pi * |t| ≤ 1 := by
          have hm := mul_le_mul_of_nonneg_left ht_le_inv2pi (by positivity : 0 ≤ 2 * Real.pi)
          have hcancel : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp [Real.pi_ne_zero]
          linarith only [hm, hcancel]
        exact div_le_one_of_le₀
          ((pow_le_one₀ (by positivity) h1).trans (by exact_mod_cast Nat.factorial_pos K))
          (Nat.cast_nonneg _)
      calc _ ≤ (2 * Real.pi * |t|) ^ K / (K.factorial : ℝ) *
              (modelExpectR q m (fun ξ => (modelSum q m ξ) ^ K) +
                ((q : ℝ) ^ 2 * L) ^ K * Real.exp (-cm * (w : ℝ))) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left hK_act (by positivity))
        _ ≤ 2 * L ^ (-3 : ℝ) + ((q : ℝ) ^ 2 * L) ^ K * Real.exp (-cm * (w : ℝ)) := by
            rw [mul_add]; exact add_le_add hmod_rem (mul_le_of_le_one_left (by positivity) hfac_le1)
        _ ≤ 2 * L ^ (-3 : ℝ) + L ^ (-3 : ℝ) / 3 := add_le_add le_rfl (hmom_err K le_rfl)
    have hmod_approx :
        ‖((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
            modelExpect q m (fun ξ => e (t * modelSum q m ξ)) - modT‖ ≤
          2 * L ^ (-3 : ℝ) := by
      have hm_bds := lltClassMass_bounds P N primeStarts d M aProg r
      have hrew : ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
            modelExpect q m (fun ξ => e (t * modelSum q m ξ)) - modT =
          ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
            modelExpect q m (fun ξ => e (t * modelSum q m ξ) -
              ∑ k ∈ Finset.range K, tay k * ((modelSum q m ξ : ℝ) : ℂ) ^ k) := by
        dsimp [modT, modelExpect]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro ξ _
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm_bds.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hm_bds.2).trans ?_
      unfold modelExpect
      rw [norm_mul, norm_inv, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg q)]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      refine le_trans ?_ hmod_rem
      unfold modelExpectR
      conv_lhs => rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro ξ _
      rw [hpow_cexp]
      have h := norm_cexp_I_sub_taylor (2 * Real.pi * t * modelSum q m ξ) K
      have heq : Complex.exp (((2 * Real.pi * t * modelSum q m ξ : ℝ) : ℂ) * Complex.I) =
          e (t * modelSum q m ξ) := by
        rw [e_eq_exp]; congr 1; push_cast; ring
      rw [heq] at h
      have hpt : ‖e (t * modelSum q m ξ) - ∑ k ∈ Finset.range K, (((2 * Real.pi * t * modelSum q m ξ : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤
          (2 * Real.pi * |t|) ^ K / (K.factorial : ℝ) * (modelSum q m ξ) ^ K := by
        refine h.trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow,
          show |modelSum q m ξ| ^ K = (modelSum q m ξ) ^ K from
            Even.pow_abs ⟨rExp, by dsimp [K]; omega⟩ _]
        ring
      exact (mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ ((q : ℝ) ^ m)⁻¹)).trans_eq (by ring)
    have hmid_approx : ‖actT - modT‖ ≤ L ^ (-3 : ℝ) := by
      dsimp [actT, modT]
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ k ∈ Finset.range K,
              ‖tay k‖ * |lltClassExpectR P N primeStarts d M aProg r
                  (fun n => (lltCenteredMiddleSum q g N P n) ^ k) -
                lltClassMass P N primeStarts d M aProg r *
                  modelExpectR q m (fun ξ => (modelSum q m ξ) ^ k)| := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            have hactC : lltClassExpect P N primeStarts d M aProg r
                  (fun n => ((lltCenteredMiddleSum q g N P n : ℝ) : ℂ) ^ k) =
                ((lltClassExpectR P N primeStarts d M aProg r
                  (fun n => (lltCenteredMiddleSum q g N P n) ^ k) : ℝ) : ℂ) := by
              simpa [Complex.ofReal_pow] using lltClassExpect_ofReal P N primeStarts d M aProg r
                (fun n => (lltCenteredMiddleSum q g N P n) ^ k)
            have hmodC : modelExpect q m (fun ξ => ((modelSum q m ξ : ℝ) : ℂ) ^ k) =
                ((modelExpectR q m (fun ξ => (modelSum q m ξ) ^ k) : ℝ) : ℂ) := by
              unfold modelExpect modelExpectR; push_cast; rfl
            rw [hactC, hmodC, mul_assoc, ← mul_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
              norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ k ∈ Finset.range K, ((1 : ℝ) / (k.factorial : ℝ)) * (L ^ (-3 : ℝ) / 3) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_lt : k < K := Finset.mem_range.mp hk
            have hk_le : (k : ℝ) ≤ (Real.log L) ^ 2 := (Nat.cast_le.mpr hk_lt.le).trans hK_le
            have ht1 : 2 * Real.pi * |t| ≤ 1 := by
              have hm := mul_le_mul_of_nonneg_left ht_le_inv2pi (by positivity : 0 ≤ 2 * Real.pi)
              have hcancel : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp [Real.pi_ne_zero]
              linarith only [hm, hcancel]
            rw [htay_norm]
            exact mul_le_mul
              (div_le_div_of_nonneg_right (pow_le_one₀ (by positivity) ht1) (Nat.cast_nonneg _))
              ((hmom r k hk_le).trans (hmom_err k hk_lt.le)) (abs_nonneg _) (by positivity)
        _ = (∑ k ∈ Finset.range K, (1 : ℝ) / (k.factorial : ℝ)) * (L ^ (-3 : ℝ) / 3) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp 1 * (L ^ (-3 : ℝ) / 3) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simpa using Real.sum_le_exp_of_nonneg zero_le_one K
        _ ≤ L ^ (-3 : ℝ) := by
            have he3 : Real.exp 1 ≤ 3 :=
              (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
                (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
            calc Real.exp 1 * (L ^ (-3 : ℝ) / 3)
                ≤ 3 * (L ^ (-3 : ℝ) / 3) := mul_le_mul_of_nonneg_right he3 (by positivity)
              _ = L ^ (-3 : ℝ) := by ring
    have htri := (norm_sub_le_norm_sub_add_norm_sub
      (lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltCenteredMiddleSum q g N P n)))
      actT
      (((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
        modelExpect q m (fun ξ => e (t * modelSum q m ξ)))).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub actT modT _))
    rw [norm_sub_rev modT] at htri
    linarith only [htri, hact_approx, hmid_approx, hmod_approx, Real.rpow_pos_of_pos hL_pos (-3 : ℝ)]
  -- Step 3: multiply by e(t * μ_q * m) and compare model char fn with Gaussian
  have hshift_eq :
      lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltMiddleDigitSum q g N P n)) =
        e (t * muQ q * (m : ℝ)) *
          lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltCenteredMiddleSum q g N P n)) := by
    unfold lltClassExpect; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    have hsum_eq : lltMiddleDigitSum q g N P n =
        muQ q * (m : ℝ) + lltCenteredMiddleSum q g N P n := by
      unfold lltMiddleDigitSum lltCenteredMiddleSum
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    dsimp only; rw [hsum_eq, mul_add, e_add]; ring
  have hstep2' :
      ‖lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltMiddleDigitSum q g N P n)) -
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          e (t * muQ q * (m : ℝ)) * charZero q t ^ m‖ ≤ 8 * L ^ (-3 : ℝ) := by
    rw [hshift_eq, ← modelExpect_char q m t]
    have heq :
        e (t * muQ q * (m : ℝ)) *
          lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltCenteredMiddleSum q g N P n)) -
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          e (t * muQ q * (m : ℝ)) * modelExpect q m (fun ξ => e (t * modelSum q m ξ)) =
        e (t * muQ q * (m : ℝ)) *
          (lltClassExpect P N primeStarts d M aProg r (fun n => e (t * lltCenteredMiddleSum q g N P n)) -
            ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
              modelExpect q m (fun ξ => e (t * modelSum q m ξ))) := by ring
    rw [heq, norm_mul, norm_e, one_mul]
    exact hstep2
  have hstep3 :
      ‖((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          e (t * muQ q * (m : ℝ)) * charZero q t ^ m -
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          e (t * muQ q * L) *
          Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)‖ ≤
        C_char * (|t| * (w : ℝ)) := by
    have hm_bds := lltClassMass_bounds P N primeStarts d M aProg r
    have hfac :
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          e (t * muQ q * (m : ℝ)) * charZero q t ^ m -
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          e (t * muQ q * L) *
          Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ) =
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
          (e (t * muQ q * (m : ℝ)) *
              (charZero q t ^ m - Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)) +
           (e (t * muQ q * (m : ℝ)) - e (t * muQ q * L)) *
              Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)) := by ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm_bds.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hm_bds.2).trans ?_
    have hexp_le1 : ‖Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := varQ_pos hq; positivity))
    have hA : ‖e (t * muQ q * (m : ℝ)) - e (t * muQ q * L)‖ ≤ 6 * Real.pi * (q : ℝ) * (|t| * (w : ℝ)) := by
      refine (norm_e_sub_e_le _ _).trans ?_
      have hmu : muQ q ≤ (q : ℝ) := by unfold muQ; linarith
      rw [show t * muQ q * (m : ℝ) - t * muQ q * L = t * muQ q * ((m : ℝ) - L) by ring,
        abs_mul, abs_mul, abs_of_nonneg (muQ_nonneg hq)]
      calc 2 * Real.pi * (|t| * muQ q * |(m : ℝ) - L|)
          ≤ 2 * Real.pi * (|t| * (q : ℝ) * (3 * (w : ℝ))) := by gcongr
        _ = 6 * Real.pi * (q : ℝ) * (|t| * (w : ℝ)) := by ring
    have hB : ‖charZero q t ^ m - Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)‖ ≤
        (6 * Real.pi ^ 2 * (q : ℝ) ^ 2 + (2 * Real.pi * (q : ℝ)) ^ 4) * (|t| * (w : ℝ)) := by
      refine (norm_charZero_pow_sub_gaussian_le hq m hL_pos.le t).trans ?_
      have ht4 : (m : ℝ) * t ^ 4 ≤ |t| * (w : ℝ) := by
        have ht3 : |t| ^ 3 ≤ C₁ ^ 3 * (Real.log L) ^ (3 / 2 : ℝ) / (L * Real.sqrt L) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg t) ht 3
          dsimp [lltNearZeroWidth] at h1
          rw [mul_pow] at h1
          have hsq3 : Real.sqrt (Real.log L / L) ^ 3 =
              (Real.log L) ^ (3 / 2 : ℝ) / (L * Real.sqrt L) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by linarith) hL_pos.le)]
            rw [show ((1 / 2 : ℝ) * (3 : ℕ)) = (3 / 2 : ℝ) by push_cast; ring,
              Real.div_rpow (by linarith) hL_pos.le]
            congr 1
            rw [Real.sqrt_eq_rpow, show L * L ^ (1 / 2 : ℝ) = L ^ (1 : ℝ) * L ^ (1 / 2 : ℝ) by simp,
              ← Real.rpow_add hL_pos]; norm_num
          rw [hsq3] at h1; simpa [mul_div_assoc] using h1
        have hLt3 : L * |t| ^ 3 ≤ 1 := by
          have := mul_le_mul_of_nonneg_left ht3 hL_pos.le
          rw [show L * (C₁ ^ 3 * (Real.log L) ^ (3 / 2 : ℝ) / (L * Real.sqrt L)) =
              C₁ ^ 3 * (Real.log L) ^ (3 / 2 : ℝ) / Real.sqrt L by field_simp [hL_pos.ne']] at this
          exact this.trans ((div_le_one (Real.sqrt_pos.mpr hL_pos)).mpr hT0_pow)
        calc (m : ℝ) * t ^ 4
            = (m : ℝ) * |t| ^ 3 * |t| := by
              rw [show t ^ 4 = |t| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
                pow_succ]; ring
          _ ≤ (L * |t| ^ 3) * |t| := by gcongr; exact hm_bounds.2
          _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hLt3 (abs_nonneg t)
          _ ≤ |t| * (w : ℝ) := by rw [one_mul]; exact le_mul_of_one_le_right (abs_nonneg t) hw_r1
      have ht2 : varQ q * t ^ 2 * |(m : ℝ) - L| ≤ 3 * (q : ℝ) ^ 2 * (|t| * (w : ℝ)) := by
        have ht2' : t ^ 2 ≤ |t| := by
          calc t ^ 2 = |t| * |t| := by rw [← sq_abs, pow_two]
            _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left ht_le1 (abs_nonneg t)
            _ = |t| := mul_one _
        have hv : varQ q ≤ (q : ℝ) ^ 2 := (varQ_le_sq q).trans (by linarith only [sq_nonneg (q : ℝ)])
        calc varQ q * t ^ 2 * |(m : ℝ) - L|
            ≤ (q : ℝ) ^ 2 * |t| * (3 * (w : ℝ)) := by gcongr
          _ = 3 * (q : ℝ) ^ 2 * (|t| * (w : ℝ)) := by ring
      have h1' : (m : ℝ) * (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 ≤ (2 * Real.pi * (q : ℝ)) ^ 4 * (|t| * (w : ℝ)) := by
        calc _ = (2 * Real.pi * (q : ℝ)) ^ 4 * ((m : ℝ) * t ^ 4) := by ring
          _ ≤ (2 * Real.pi * (q : ℝ)) ^ 4 * (|t| * (w : ℝ)) := mul_le_mul_of_nonneg_left ht4 (by positivity)
      have h2' : 2 * Real.pi ^ 2 * varQ q * t ^ 2 * |(m : ℝ) - L| ≤ 6 * Real.pi ^ 2 * (q : ℝ) ^ 2 * (|t| * (w : ℝ)) := by
        calc _ = 2 * Real.pi ^ 2 * (varQ q * t ^ 2 * |(m : ℝ) - L|) := by ring
          _ ≤ 2 * Real.pi ^ 2 * (3 * (q : ℝ) ^ 2 * (|t| * (w : ℝ))) := mul_le_mul_of_nonneg_left ht2 (by positivity)
          _ = _ := by ring
      linarith only [h1', h2']
    calc _ ≤ ‖e (t * muQ q * (m : ℝ))‖ *
              ‖charZero q t ^ m - Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)‖ +
            ‖e (t * muQ q * (m : ℝ)) - e (t * muQ q * L)‖ *
              ‖Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)‖ := by
          exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ 1 * ((6 * Real.pi ^ 2 * (q : ℝ) ^ 2 + (2 * Real.pi * (q : ℝ)) ^ 4) * (|t| * (w : ℝ))) +
            (6 * Real.pi * (q : ℝ) * (|t| * (w : ℝ))) * 1 := by
          rw [norm_e]
          exact add_le_add (mul_le_mul_of_nonneg_left hB zero_le_one)
            (mul_le_mul hA hexp_le1 (norm_nonneg _) (by positivity))
      _ = C_char * (|t| * (w : ℝ)) := by dsimp [C_char]; ring
  -- Final triangle inequality
  have htri := (norm_sub_le_norm_sub_add_norm_sub
    (lltClassExpect P N primeStarts d M aProg r
      (fun n => e (t * (Targets.floorDigitSum q P.eval n : ℝ))))
    (lltClassExpect P N primeStarts d M aProg r
      (fun n => e (t * lltMiddleDigitSum q g N P n)))
    (((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
      e (t * muQ q * L) *
      Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ))).trans
    (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _
      (((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) *
        e (t * muQ q * (m : ℝ)) * charZero q t ^ m) _))
  have htw_nn : 0 ≤ |t| * (w : ℝ) := by positivity
  have hL3_nn : 0 ≤ L ^ (-3 : ℝ) := (Real.rpow_pos_of_pos hL_pos (-3 : ℝ)).le
  have hCt_nn : 0 ≤ C_trunc := by dsimp [C_trunc]; positivity
  have hCc_nn : 0 ≤ C_char := by dsimp [C_char]; positivity
  have hbound : (C_trunc + C_char) * (|t| * (w : ℝ)) + 8 * L ^ (-3 : ℝ) ≤
      (C_trunc + C_char + 8) * (|t| * (w : ℝ) + L ^ (-3 : ℝ)) := by
    have ha : 0 ≤ (C_trunc + C_char) * L ^ (-3 : ℝ) := mul_nonneg (add_nonneg hCt_nn hCc_nn) hL3_nn
    have hb : 0 ≤ 8 * (|t| * (w : ℝ)) := mul_nonneg (by norm_num) htw_nn
    linarith only [ha, hb]
  dsimp [C_tot]
  linarith only [htri, hstep1, hstep2', hstep3, hbound]

end

end GelfondSarnak.LocalLimit
