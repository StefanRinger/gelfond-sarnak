import GelfondSarnak.PisotOrbits.Statements
import GelfondSarnak.PisotNumeration.CXQudFoldDig
import GelfondSarnak.PisotNumeration.CQuadNeg

/-!
# Lemma `c:quadratic-finiteness` for `t ∈ 𝒪` and Lemma `ccost:fold` for `t, t' ≥ 0` (the paper)

* `cQuadFinitenessNeg_holds`, `cQuadFinitenessPos_holds`: Lemma `c:quadratic-finiteness`, first
  sentences, in both norms for `t = x + yβ ∈ 𝒪` (for nonnegative integers this is
  `PisotNumeration.CQuadData.cquad_finite`; the proof is the same: normalize `t/β^N = u + wβ ∈ [0, 1)`
  and run the greedy orbit, `PisotNumeration.CQuadData.cquad_orbit_zero_neg`, `cquad_orbit_zero_pos`).
* `cqf_neg_legal`: in negative norm a greedy digit `⌊β⌋` is followed by `0`, for every real
  `x ≥ 0` (copy of `PisotNumeration.CQuadData.cquad_neg_legal`, which is stated for integers).
* `cFoldForm_holds`: Lemma `ccost:fold`, (ccost:fold-form), for every `t ∈ 𝒪` with `t, t' ≥ 0`.
  The proof follows the integer case (`PisotNumeration.CQuadData.cxqud_fold_digits`, by the
  converse direction): shift the digits of `t` by an even amount `2L` so that they sit at the
  places `≥ 0`, run the transition from the top (`PisotNumeration.cxqudH`), and show with the telescoping
  identity `PisotNumeration.cxqud_fold_value` and the conjugation `t β^{2L} ↦ t' γ^{2L}` that the final
  carry vanishes and that the emitted legal word is the greedy expansion of `t'`
  (`PisotNumeration.cq_greedy_of_tails`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Polynomial Finset

/-! ### Finiteness -/

/-- The normalized element: `t/β^N = u + wβ`, with conjugate `t'(σβ)^N = u + wγ`. -/
theorem cqf_normalize (q : CQuadData) (x y : ℤ) (N : ℕ) :
    ∃ u w : ℤ, cfoldT q x y / q.β ^ N = u + w * q.β ∧
      cfoldT' q x y * (q.σ * q.β) ^ N = u + w * q.γ := by
  obtain ⟨u, w, hu, hu'⟩ := q.pair ((C x + C y * X) * (C q.σ * (C q.a - X)) ^ N)
  obtain ⟨hp1, hp2⟩ := q.inv_pow_poly N
  rw [map_mul, hp1] at hu
  rw [map_mul, hp2] at hu'
  simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at hu hu'
  refine ⟨u, w, ?_, ?_⟩
  · rw [← hu]; unfold cfoldT; ring
  · rw [← hu']; unfold cfoldT'; ring

/-- From a vanishing orbit of `t/β^N`, `N = t(t)`, the remainders of `t` vanish far below. -/
theorem cqf_finite_of_orbit (q : CQuadData) {τ : ℝ} (ht : 0 ≤ τ) {u w : ℤ}
    (hx : τ / q.β ^ topPlace q.β τ = u + w * q.β) {m : ℕ}
    (hm : (betaMap q.β)^[m] ((u : ℝ) + w * q.β) = 0) :
    ∀ l : ℤ, l ≤ -(m : ℤ) → cqRem q.β τ l = 0 := by
  intro l hl
  have hβ := q.one_lt
  set N := topPlace q.β τ with hN
  have hz : ∀ k : ℕ, cqRem q.β τ ((N : ℤ) - (m + k : ℕ)) = 0 := by
    intro k
    rw [cqRem_iter hβ ht N le_rfl, Nat.add_comm, Function.iterate_add_apply, hx, hm,
      CQuadData.cq_iterate_zero]
  have := hz (N - m - l).toNat
  rwa [show (N : ℤ) - ((m + (N - m - l).toNat : ℕ) : ℤ) = l by
    have : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    push_cast; omega] at this

/-- Paper: Lemma `c:quadratic-finiteness`, negative norm: "For `σ = −1`, every nonnegative
`t ∈ 𝒪` has a finite greedy expansion." -/
theorem cQuadFinitenessNeg_holds : CQuadFinitenessNegStatement := by
  intro q hσ x y ht
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  obtain ⟨u, w, hx, -⟩ := cqf_normalize q x y (topPlace q.β (cfoldT q x y))
  have hx0 : 0 ≤ (u : ℝ) + w * q.β := by rw [← hx]; exact div_nonneg ht (pow_pos hb0 _).le
  have hx1 : (u : ℝ) + w * q.β < 1 := by
    rw [← hx, div_lt_one (pow_pos hb0 _)]; exact lt_pow_topPlace hβ _
  obtain ⟨m, hm⟩ := q.cquad_orbit_zero_neg hσ (2 * |w| + (if w < 0 then 1 else 0)).toNat u w
    (Int.self_le_toNat _) hx0 hx1
  exact ⟨m, cqf_finite_of_orbit q ht hx hm⟩

/-- Paper: Lemma `c:quadratic-finiteness`, positive norm: "For `σ = 1`, every `t ∈ 𝒪` with
`t, t' ≥ 0` has a finite greedy expansion." -/
theorem cQuadFinitenessPos_holds : CQuadFinitenessPosStatement := by
  intro q hσ x y ht ht'
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  obtain ⟨u, w, hx, hx'⟩ := cqf_normalize q x y (topPlace q.β (cfoldT q x y))
  have hx0 : 0 ≤ (u : ℝ) + w * q.β := by rw [← hx]; exact div_nonneg ht (pow_pos hb0 _).le
  have hx1 : (u : ℝ) + w * q.β < 1 := by
    rw [← hx, div_lt_one (pow_pos hb0 _)]; exact lt_pow_topPlace hβ _
  obtain ⟨ha3, hb1, -, hg0, hg1, hg2⟩ := q.pos_range hσ
  have hconj : (0 : ℝ) ≤ u + w * q.γ := by
    rw [← hx', hσ]; push_cast; rw [one_mul]; positivity
  have hw : w ≤ 0 := by
    have hd : 1 < q.β - q.γ := by
      have : (3 : ℝ) ≤ q.a := by exact_mod_cast ha3
      linarith
    have : (w : ℝ) * (q.β - q.γ) < 1 := by nlinarith
    have : (w : ℝ) < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have : w < 1 := by exact_mod_cast this
    omega
  obtain ⟨m, hm⟩ := q.cquad_orbit_zero_pos hσ (-w).toNat u w hw (by omega) hx0 hx1
  exact ⟨m, cqf_finite_of_orbit q ht hx hm⟩

/-! ### Legality and the conjugation -/

theorem cqf_floor_eq (q : CQuadData) (hσ : q.σ = -1) : ((⌊q.β⌋₊ : ℕ) : ℤ) = q.a := by
  rw [q.neg_floor hσ]
  exact Int.toNat_of_nonneg (by have := (q.neg_range hσ).1; omega)

theorem cqf_floor_eq_real (q : CQuadData) (hσ : q.σ = -1) : ((⌊q.β⌋₊ : ℕ) : ℝ) = q.a := by
  have := cqf_floor_eq q hσ
  exact_mod_cast this

/-- Paper: c:quadratic-finiteness (legality for negative norm), for every real `x ≥ 0`: a
greedy digit `⌊β⌋` is followed by `0` (copy of `PisotNumeration.CQuadData.cquad_neg_legal`). -/
theorem cqf_neg_legal (q : CQuadData) (h : q.σ = -1) {x : ℝ} (hx0 : 0 ≤ x) (l : ℤ)
    (hl : cqDig q.β x l = ⌊q.β⌋₊) : cqDig q.β x (l - 1) = 0 := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have hsucc := cqRem_succ hβ hx0 l
  have hmem := cqRem_mem hβ hx0 (l + 1)
  have hA := cqf_floor_eq_real q h
  rw [hl, hA] at hsucc
  have hsq := q.sq_eq
  rw [h] at hsq
  have hc : (q.β - q.a) * q.β = 1 := by push_cast at hsq; nlinarith
  have hr : q.β * cqRem q.β x l < 1 := by
    have h1 : cqRem q.β x l < q.β - q.a := by nlinarith [hmem.2]
    have h2 : q.β * cqRem q.β x l < q.β * (q.β - q.a) := mul_lt_mul_of_pos_left h1 hb0
    linarith
  unfold cqDig
  rw [show l - 1 + 1 = l by ring]
  exact Nat.floor_eq_zero.2 hr

theorem cqf_dig_zero_of_rem {β x : ℝ} {l : ℤ} (h0 : cqRem β x (l + 1) = 0) : cqDig β x l = 0 := by
  unfold cqDig; rw [h0, mul_zero]; simp

/-- Conjugation of a finite expansion: `t β^n = ∑_{j<M} e_j β^j` gives `t' γ^n = ∑_{j<M} e_j γ^j`.
-/
theorem cqf_conj_sum (q : CQuadData) (x y : ℤ) (n M : ℕ) (e : ℕ → ℕ)
    (h : cfoldT q x y * q.β ^ n = ∑ j ∈ range M, (e j : ℝ) * q.β ^ j) :
    cfoldT' q x y * q.γ ^ n = ∑ j ∈ range M, (e j : ℝ) * q.γ ^ j := by
  set P : ℤ[X] := ∑ j ∈ range M, C (e j : ℤ) * X ^ j - (C x + C y * X) * X ^ n with hP
  have h0 : aeval q.β P = 0 := by
    simp only [hP, map_sub, map_sum, map_mul, map_add, map_pow, aeval_X, map_intCast,
      map_natCast, eq_intCast]
    rw [← h]; unfold cfoldT; ring
  have h1 := q.conj P h0
  simp only [hP, map_sub, map_sum, map_mul, map_add, map_pow, aeval_X, map_intCast,
    map_natCast, eq_intCast] at h1
  unfold cfoldT'
  linarith

/-! ### Lemma `ccost:fold`, (ccost:fold-form) -/

/-- Paper: Lemma `ccost:fold`, first assertion (ccost:fold-form), for every `t ∈ 𝒪` with
`t, t' ≥ 0` in negative norm: there is a finitely supported binary `h` with
`u_k − U_k = h_k − h_{k−1}` and `v_k + V_k = a h_k` for all `k ∈ ℤ`. -/
theorem cFoldForm_holds : CFoldFormStatement := by
  intro q hσ x y ht ht'
  have hβ := q.one_lt
  have hb := q.beta_pos
  set τ := cfoldT q x y with hτ
  set τ' := cfoldT' q x y with hτ'
  set A := ⌊q.β⌋₊ with hA
  have hAa : (A : ℝ) = q.a := cqf_floor_eq_real q hσ
  have hA1 : 1 ≤ A := Nat.le_floor (by simpa using hβ.le)
  obtain ⟨m, hm⟩ := cQuadFinitenessNeg_holds q hσ x y ht
  set L : ℕ := m + 1 with hL
  set Kp : ℕ := topPlace q.β τ + L with hKp
  set dh : ℕ → ℕ := fun j => cqDig q.β τ ((j : ℤ) - 2 * L) with hdh
  have hlow : ∀ l : ℤ, l ≤ -(m : ℤ) - 1 → cqDig q.β τ l = 0 := fun l hl =>
    cqf_dig_zero_of_rem (hm (l + 1) (by omega))
  have hyp : CXQudFoldHyp A dh Kp := by
    refine ⟨hA1, fun i => cqDig_le hβ ht _, fun i hi => ?_, fun i hi => ?_⟩
    · have := cqf_neg_legal q hσ ht _ hi
      simp only [hdh] at this ⊢
      rwa [show ((i + 1 : ℕ) : ℤ) - 2 * L - 1 = (i : ℤ) - 2 * L by push_cast; ring] at this
    · exact cqDig_high hβ ht (by simp only [hKp] at hi; omega)
  set E := cxqudE A dh Kp with hE
  set H := cxqudH dh Kp with hH
  have hdh0 : dh 0 = 0 := hlow _ (by simp only [hL]; push_cast; omega)
  -- `t β^{2L} = ∑ dh_j β^j`
  have hexp : τ * q.β ^ (2 * L) = ∑ j ∈ range (2 * Kp + 1), (dh j : ℝ) * q.β ^ j := by
    have h := cq_value hβ ht (-(2 * L : ℤ)) (2 * Kp + 1)
    have hm' : ∀ l : ℤ, l ≤ -(m : ℤ) → cqRem q.β τ l = 0 := hm
    rw [hm' (-(2 * L : ℤ)) (by simp only [hL]; push_cast; omega), zero_mul, add_zero,
      cqRem_high (by simp only [hKp]; push_cast; omega)] at h
    have hz : q.β ^ (-(2 * L : ℤ) + ((2 * Kp + 1 : ℕ) : ℤ)) ≠ 0 := (zpow_pos hb _).ne'
    rw [div_mul_cancel₀ _ hz] at h
    rw [h, mul_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hdh]
    rw [show (j : ℤ) - 2 * L = -(2 * L : ℤ) + j by ring, mul_left_comm,
      ← zpow_natCast q.β (2 * L), ← zpow_add₀ hb.ne',
      show ((2 * L : ℕ) : ℤ) + (-(2 * L : ℤ) + j) = (j : ℤ) by push_cast; ring, zpow_natCast]
  have hconj := cqf_conj_sum q x y (2 * L) (2 * Kp + 1) dh hexp
  have hγ : q.γ = -q.β⁻¹ := by rw [q.neg_gamma hσ]; ring
  have hγ2 : q.γ ^ (2 * L) = (q.β⁻¹) ^ (2 * L) := by
    rw [hγ, pow_mul, pow_mul, neg_sq]
  -- the emitted word and its value
  have hρ : (A : ℝ) * q.β⁻¹ + q.β⁻¹ ^ 2 = 1 := by
    have := q.cxqud_neg_sq hσ
    field_simp
    linarith
  have hval := cxqud_fold_value hyp q.β⁻¹ hρ
  rw [← hγ] at hval
  set N := ∑ i ∈ range (2 * Kp), (E i : ℝ) * q.β⁻¹ ^ (i + 1) with hN
  have hs' : ∑ i ∈ range (2 * Kp), (dh (i + 1) : ℝ) * q.γ ^ (i + 1) = τ' * q.γ ^ (2 * L) := by
    rw [hconj, sum_range_succ' _ (2 * Kp), hdh0]
    simp
  rw [hs'] at hval
  -- the emitted word as a two-sided string for `t'`
  set lo : ℤ := 2 * L - 2 * Kp with hlo
  set f : ℤ → ℕ := fun l => if l < 2 * L then E (2 * L - 1 - l).toNat else 0 with hf
  have hfle : ∀ l, f l ≤ A := fun l => by
    simp only [hf]; split_ifs
    · exact cxqudE_le hyp _
    · exact Nat.zero_le _
  have hfleg : ∀ l, f l = A → f (l - 1) = 0 := fun l hl => by
    simp only [hf] at hl ⊢
    split_ifs at hl with h
    · rw [ite_eq_left (by omega), show (2 * (L : ℤ) - 1 - (l - 1)).toNat =
        (2 * (L : ℤ) - 1 - l).toNat + 1 by omega]
      exact cxqudE_legal hyp hl
    · exact absurd hl.symm (by omega)
  have hfsupp : ∀ l, (l < lo ∨ 2 * (L : ℤ) ≤ l) → f l = 0 := fun l hl => by
    simp only [hf]
    split_ifs with h
    · exact cxqudE_ge hyp (by simp only [hlo] at hl; omega)
    · rfl
  have htail := q.cxqud_neg_tails hσ f lo hfle hfleg
  have hNtail : cqTail q.β f lo (2 * L) = N := by
    unfold cqTail
    rw [show (2 * (L : ℤ) - lo).toNat = 2 * Kp by simp only [hlo]; omega, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [hf]
    rw [ite_eq_left (by simp only [hlo]; omega),
      show (2 * (L : ℤ) - 1 - (lo + ((2 * Kp - 1 - j : ℕ) : ℤ))).toNat = j by
        simp only [hlo]; omega,
      show lo + ((2 * Kp - 1 - j : ℕ) : ℤ) - 2 * L = -((j : ℤ) + 1) by simp only [hlo]; omega,
      zpow_neg, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, inv_pow]
  have hN1 : N < 1 := by rw [← hNtail]; exact htail _ (by simp only [hlo]; omega)
  have hN0 : 0 ≤ N := sum_nonneg fun i _ => by positivity
  -- the final carry vanishes and `N = t' γ^{2L}`
  have hs0 : 0 ≤ τ' * q.γ ^ (2 * L) := by rw [hγ2]; positivity
  have hH0 : H 0 = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have hc' : cxqudH dh Kp 0 = true := hc
    rw [hc'] at hval
    simp only [Bool.toNat_true, Nat.cast_one] at hval
    linarith
  have hNs : N = τ' * q.γ ^ (2 * L) := by
    rw [hval, show cxqudH dh Kp 0 = false from hH0]; simp
  -- the emitted word is the greedy expansion of `t'`
  have hτ'val : τ' = cqTail q.β f lo (2 * L) * q.β ^ (2 * (L : ℤ)) := by
    rw [hNtail, hNs, hγ2, mul_assoc, show (2 * (L : ℤ)) = ((2 * L : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← mul_pow, inv_mul_cancel₀ hb.ne', one_pow, mul_one]
  have hgr := (cq_greedy_of_tails hβ f lo (2 * L) (by simp only [hlo]; omega) (by omega)
    hfsupp hτ'val (fun l hl hl2 => htail l hl)).1
  -- the carries on `ℤ`
  set h : ℤ → ℕ := fun k => if -(L : ℤ) ≤ k then (H (k + L).toNat).toNat else 0 with hh
  have hE0 : ∀ j : ℕ, (E (2 * j) : ℝ) = A * ((H j).toNat : ℝ) - dh (2 * j + 1) :=
    fun j => cxqudE_even_cast hyp j
  have hE1 : ∀ j : ℕ, (E (2 * j + 1) : ℝ) =
      dh (2 * j + 2) + ((H j).toNat : ℝ) - ((H (j + 1)).toNat : ℝ) := fun j => cxqudE_odd_cast j
  refine ⟨h, fun k => ?_, ⟨Kp + L + 1, fun k hk => ?_⟩, fun k => ?_⟩
  · simp only [hh]; split_ifs
    · exact Bool.toNat_le _
    · exact Nat.zero_le _
  · simp only [hh]
    split_ifs with h1
    · have hk' : Kp ≤ (k + L).toNat := by
        rcases abs_cases k with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at hk <;> omega
      rw [show H (k + L).toNat = false from cxqudH_ge hk']; rfl
    · rfl
  · show ((cqDig q.β τ (2 * k) : ℤ) - (cqDig q.β τ' (-(2 * k)) : ℤ) = (h k : ℤ) - h (k - 1)) ∧
      ((cqDig q.β τ (2 * k + 1) : ℤ) + (cqDig q.β τ' (-(2 * k + 1)) : ℤ) = q.a * h k)
    rw [hgr, hgr]
    by_cases hk : -(L : ℤ) ≤ k
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (j : ℤ) - L := ⟨(k + L).toNat, by omega⟩
      subst hj
      have hhk : h ((j : ℤ) - L) = (H j).toNat := by
        simp only [hh]; rw [ite_eq_left hk, show ((j : ℤ) - L + L).toNat = j by omega]
      have hd1 : cqDig q.β τ (2 * ((j : ℤ) - L) + 1) = dh (2 * j + 1) := by
        simp only [hdh]; congr 1; push_cast; ring
      have hd0 : cqDig q.β τ (2 * ((j : ℤ) - L)) = dh (2 * j) := by
        simp only [hdh]; congr 1; push_cast; ring
      have hf1 : f (-(2 * ((j : ℤ) - L) + 1)) = E (2 * j) := by
        simp only [hf]; rw [ite_eq_left (by omega)]; congr 1; omega
      rw [hd1, hd0, hf1, hhk]
      constructor
      · rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          have hf0 : f (-(2 * (((0 : ℕ) : ℤ) - L))) = 0 :=
            hfsupp _ (Or.inr (by push_cast; omega))
          have hhk' : h (((0 : ℕ) : ℤ) - L - 1) = 0 := by
            simp only [hh]; rw [ite_eq_right (by push_cast; omega)]
          rw [hf0, hhk', show dh (2 * 0) = 0 from hdh0, show H 0 = false from hH0]
          simp
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          have hf0 : f (-(2 * (((i + 1 : ℕ) : ℤ) - L))) = E (2 * i + 1) := by
            simp only [hf]; rw [ite_eq_left (by push_cast; omega)]; congr 1; push_cast; omega
          have hhk' : h (((i + 1 : ℕ) : ℤ) - L - 1) = (H i).toNat := by
            simp only [hh]
            rw [ite_eq_left (by push_cast; omega),
              show (((i + 1 : ℕ) : ℤ) - L - 1 + L).toNat = i by push_cast; omega]
          rw [hf0, hhk']
          have e := hE1 i
          rw [show 2 * i + 2 = 2 * (i + 1) by ring] at e
          have : ((dh (2 * (i + 1)) : ℤ) - (E (2 * i + 1) : ℤ) : ℝ) =
              (((H (i + 1)).toNat : ℤ) - ((H i).toNat : ℤ) : ℝ) := by
            push_cast; rw [e]; ring
          exact_mod_cast this
      · have e := hE0 j
        have : ((dh (2 * j + 1) : ℤ) + (E (2 * j) : ℤ) : ℝ) = (q.a * ((H j).toNat : ℤ) : ℝ) := by
          push_cast; rw [e, hAa]; ring
        exact_mod_cast this
    · push Not at hk
      have hhk : h k = 0 := by simp only [hh]; rw [ite_eq_right (by omega)]
      have hhk' : h (k - 1) = 0 := by simp only [hh]; rw [ite_eq_right (by omega)]
      rw [hlow _ (by omega), hlow _ (by omega), hfsupp _ (Or.inr (by omega)),
        hfsupp _ (Or.inr (by omega)), hhk, hhk']
      simp

/-! ### (ccost:fold-transition) -/

/-- Paper: Lemma `ccost:fold`, (ccost:fold-transition): every binary `h` with
(ccost:fold-form) for the digits of `t, t'` obeys `h_{k−1} = 1{v_{k−1} > 0 ∨ (u_k = 0 ∧ h_k = 1)}`,
`U_k = u_k + h_{k−1} − h_k`, `V_{k−1} = a h_{k−1} − v_{k−1}`. As in the paper: "If `v_{k−1} > 0`
or `u_k = 0, h_k = 1`, the equations force `h_{k−1} = 1`. If `v_{k−1} = 0, h_{k−1} = 1`, then
`V_{k−1} = a` forces `U_k = 0` by legality in the reversed indexing. Thus `u_k = 0, h_k = 1`." -/
theorem cFoldTransition_holds : CFoldTransitionStatement := by
  intro q hσ x y ht ht' h hh hrel k
  have hAz := cqf_floor_eq q hσ
  have r1 := (hrel k).1
  have r2 := (hrel (k - 1)).2
  simp only at r1 r2
  rw [show 2 * (k - 1) + 1 = 2 * k - 1 by ring] at r2
  have hk1 := hh (k - 1)
  have hk := hh k
  refine ⟨?_, by linarith, by linarith⟩
  split_ifs with hc
  · rcases hc with hv | ⟨hu, hk1'⟩
    · by_contra hne
      have h0 : h (k - 1) = 0 := by omega
      rw [h0] at r2
      push_cast at r2
      have : (0 : ℤ) < cqDig q.β (cfoldT q x y) (2 * k - 1) := by exact_mod_cast hv
      have : (0 : ℤ) ≤ cqDig q.β (cfoldT' q x y) (-(2 * k - 1)) := Nat.cast_nonneg _
      linarith
    · rw [hu, hk1'] at r1
      push_cast at r1
      have : (0 : ℤ) ≤ cqDig q.β (cfoldT' q x y) (-(2 * k)) := Nat.cast_nonneg _
      omega
  · push Not at hc
    obtain ⟨hv, hu⟩ := hc
    have hv0 : cqDig q.β (cfoldT q x y) (2 * k - 1) = 0 := by omega
    by_contra hne
    have h1 : h (k - 1) = 1 := by omega
    rw [hv0, h1] at r2
    push_cast at r2
    have hD : cqDig q.β (cfoldT' q x y) (-(2 * k - 1)) = ⌊q.β⌋₊ := by
      have : (cqDig q.β (cfoldT' q x y) (-(2 * k - 1)) : ℤ) = ((⌊q.β⌋₊ : ℕ) : ℤ) := by
        rw [hAz]; linarith
      exact_mod_cast this
    have hleg := cqf_neg_legal q hσ ht' _ hD
    rw [show -(2 * k - 1) - 1 = -(2 * k) by ring] at hleg
    rw [hleg, h1] at r1
    push_cast at r1
    have hu0 : cqDig q.β (cfoldT q x y) (2 * k) = 0 := by omega
    exact absurd (hu hu0) (by omega)

/-! ### (ccost:fold-depth) -/

/-- Paper: Lemma `ccost:fold`, (ccost:fold-depth): "For a positive integer `v` the terminal
depth is `j(v) = 2⌈½⌊log_β v⌋⌉`." Proof as in the paper: "At the top nonzero pair
`(u_k, v_{k−1})` of an integer `v`, we have `h_k = 0` and `U_k > 0`, all `U_l` for `l > k` and
`V_l` for `l ≥ k` being zero. For `k > 0` this gives the lowest digit at `−2k`. If the highest
digit has index zero, `1 ≤ v ≤ a` is a single digit." -/
theorem cFoldDepth_holds : CFoldDepthStatement := by
  intro q hσ v hv
  have hβ := q.one_lt
  have hb := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have e1 : cfoldT q (v : ℤ) 0 = (v : ℝ) := by unfold cfoldT; push_cast; ring
  have e2 : cfoldT' q (v : ℤ) 0 = (v : ℝ) := by unfold cfoldT'; push_cast; ring
  have ht : 0 ≤ cfoldT q (v : ℤ) 0 := by rw [e1]; exact hv0
  have ht' : 0 ≤ cfoldT' q (v : ℤ) 0 := by rw [e2]; exact hv0
  obtain ⟨h, hbin, ⟨Kh, hsupp⟩, hrel⟩ := cFoldForm_holds q hσ v 0 ht ht'
  have htr := cFoldTransition_holds q hσ v 0 ht ht' h hbin hrel
  rw [e1, e2] at htr
  -- the top place `n = t(v) − 1`
  set T := topPlace q.β (v : ℝ) with hT
  have hT1 : 1 ≤ T := by
    by_contra h0
    have : T = 0 := by omega
    have := lt_pow_topPlace hβ (v : ℝ)
    rw [← hT, ‹T = 0›, pow_zero] at this
    linarith
  set n : ℤ := (T : ℤ) - 1 with hn
  have hn0 : 0 ≤ n := by omega
  have hvlow : q.β ^ (T - 1) ≤ (v : ℝ) := by
    have := Nat.notMem_of_lt_sInf (s := {K : ℕ | (v : ℝ) < q.β ^ K}) (m := T - 1)
      (by rw [← topPlace]; omega)
    simpa using this
  have hvup : (v : ℝ) < q.β ^ T := lt_pow_topPlace hβ _
  -- the digits of `v`
  have hdhigh : ∀ i : ℤ, n + 1 ≤ i → cqDig q.β (v : ℝ) i = 0 := fun i hi =>
    cqDig_high hβ hv0 (by omega)
  have hdtop : 1 ≤ cqDig q.β (v : ℝ) n := by
    unfold cqDig
    rw [cqRem_high (show (T : ℤ) ≤ n + 1 by omega), show n + 1 = ((T : ℕ) : ℤ) by omega,
      zpow_natCast]
    refine Nat.le_floor ?_
    have hTp : q.β ^ T = q.β * q.β ^ (T - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hT1]
    rw [hTp, Nat.cast_one, mul_div_assoc', mul_div_mul_left _ _ hb.ne', one_le_div (pow_pos hb _)]
    exact hvlow
  -- `⌊log_β v⌋ = n`
  have hlog : ⌊Real.logb q.β (v : ℝ)⌋ = n := by
    rw [Int.floor_eq_iff]
    have hv0' : (0 : ℝ) < v := by linarith
    constructor
    · rw [Real.le_logb_iff_rpow_le hβ hv0', hn, show (((T : ℤ) - 1 : ℤ) : ℝ) = ((T - 1 : ℕ) : ℝ) by
        push_cast [Nat.cast_sub hT1]; ring, Real.rpow_natCast]
      exact hvlow
    · rw [Real.logb_lt_iff_lt_rpow hβ hv0', hn, show (((T : ℤ) - 1 : ℤ) : ℝ) + 1 = ((T : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
      exact hvup
  rw [hlog]
  set kk : ℤ := ⌈(n : ℝ) / 2⌉ with hkk
  have hkk1 : (n : ℝ) / 2 ≤ kk := Int.le_ceil _
  have hkk2 : (kk : ℝ) < (n : ℝ) / 2 + 1 := Int.ceil_lt_add_one _
  have hnk : n = 2 * kk ∨ n = 2 * kk - 1 := by
    have h1 : n ≤ 2 * kk := by
      have : (n : ℝ) ≤ 2 * kk := by linarith
      exact_mod_cast this
    have h2 : 2 * kk - 2 < n := by
      have : (2 * kk - 2 : ℝ) < n := by linarith
      exact_mod_cast this
    omega
  have hkk0 : 0 ≤ kk := by omega
  -- the carries vanish from `kk` on
  have hzero : ∀ l : ℤ, kk ≤ l → h l = 0 := by
    have key : ∀ i : ℕ, ∀ l : ℤ, kk ≤ l → (Kh : ℤ) - i ≤ l → h l = 0 := by
      intro i
      induction i with
      | zero =>
        intro l _ hl
        exact hsupp l (by rw [abs_of_nonneg (by omega)]; omega)
      | succ i ih =>
        intro l hl1 hl2
        by_cases hl3 : (Kh : ℤ) - i ≤ l
        · exact ih l hl1 hl3
        · have hnext := ih (l + 1) (by omega) (by omega)
          have ht1 := (htr (l + 1)).1
          rw [show l + 1 - 1 = l by ring, hnext, hdhigh (2 * (l + 1) - 1) (by omega)] at ht1
          simpa using ht1
    intro l hl
    exact key (Kh - l).toNat l hl (by omega)
  -- the digits of `v'` below the top pair
  have hU : 1 ≤ cqDig q.β (v : ℝ) (-(2 * kk)) := by
    have h2 := (htr kk).2.1
    rw [hzero kk le_rfl] at h2
    rcases hnk with h3 | h3
    · have := hdtop; rw [h3] at this
      have : (1 : ℤ) ≤ cqDig q.β (v : ℝ) (-(2 * kk)) := by
        rw [h2]; push_cast; have := Nat.cast_nonneg (α := ℤ) (h (kk - 1)); omega
      exact_mod_cast this
    · have hd := hdtop; rw [h3] at hd
      have h1 := (htr kk).1
      rw [ite_eq_left (Or.inl (by omega))] at h1
      rw [h1] at h2
      have : (1 : ℤ) ≤ cqDig q.β (v : ℝ) (-(2 * kk)) := by
        rw [h2]; push_cast; have := Nat.cast_nonneg (α := ℤ) (cqDig q.β (v : ℝ) (2 * kk)); omega
      exact_mod_cast this
  have hDlow : ∀ i : ℤ, 2 * kk < i → cqDig q.β (v : ℝ) (-i) = 0 := by
    intro i hi
    obtain ⟨l, rfl | rfl⟩ : ∃ l, i = 2 * l ∨ i = 2 * l - 1 := ⟨(i + 1) / 2, by omega⟩
    · have h2 := (htr l).2.1
      rw [hzero l (by omega), hzero (l - 1) (by omega), hdhigh (2 * l) (by omega)] at h2
      simp only [Nat.cast_zero, add_zero, sub_zero] at h2
      exact_mod_cast h2
    · have h3 := (htr l).2.2
      rw [hzero (l - 1) (by omega), hdhigh (2 * l - 1) (by omega)] at h3
      simp only [Nat.cast_zero, mul_zero, sub_zero] at h3
      exact_mod_cast h3
  -- the depth
  have hle : q.cxqudDepth v ≤ (2 * kk).toNat := by
    refine q.cxqudDepth_le v fun i hi => ?_
    unfold CQuadData.cxqudNegDig
    exact hDlow _ (by omega)
  have hge : (2 * kk).toNat ≤ q.cxqudDepth v := by
    by_contra hlt
    push Not at hlt
    have hk1 : 1 ≤ kk := by omega
    have := q.cxqudDepth_spec v (i := (2 * kk).toNat - 1) (by omega)
    unfold CQuadData.cxqudNegDig at this
    rw [show -((((2 * kk).toNat - 1 : ℕ) : ℤ) + 1) = -(2 * kk) by omega] at this
    omega
  have : q.cxqudDepth v = (2 * kk).toNat := le_antisymm hle hge
  rw [this]
  omega

/-! ### The converse -/

/-- A finitely supported function on `ℤ` summed over a window `[lo, lo + N)`. -/
theorem cqf_finsum_eq (f : ℤ → ℝ) (M : ℕ) (hf : ∀ i : ℤ, (M : ℤ) ≤ |i| → f i = 0) (lo : ℤ)
    (N : ℕ) (hlo : lo ≤ -(M : ℤ)) (hN : (M : ℤ) ≤ lo + N) :
    ∑ᶠ i : ℤ, f i = ∑ n ∈ range N, f (lo + n) := by
  have hsub : Function.support f ⊆ ↑((range N).image fun n : ℕ => lo + n) := by
    intro i hi
    have hi' : |i| < M := by
      by_contra hc; push Not at hc; exact hi (hf i hc)
    rw [abs_lt] at hi'
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨(i - lo).toNat, by omega, by omega⟩
  rw [finsum_eq_sum_of_support_subset f hsub, sum_image (fun a _ b _ hab => by
    simpa using hab)]

/-- Paper: Lemma `ccost:fold`, second assertion: "Conversely, two finite legal words satisfying
these relations represent conjugate values [...] by telescoping, since `1 + aβ − β² = 0`.
Legality gives the greedy words." -/
theorem cFoldConverse_holds : CFoldConverseStatement := by
  intro q hσ d D h K hsupp hd hD hh hrel
  have hβ := q.one_lt
  have hb := q.beta_pos
  have hAn : ⌊q.β⌋₊ = q.a.toNat := q.neg_floor hσ
  have hAa : ((q.a.toNat : ℕ) : ℝ) = q.a := by rw [← hAn]; exact cqf_floor_eq_real q hσ
  have ha1 : (1 : ℤ) ≤ q.a := (q.neg_range hσ).1
  have hsq : q.β ^ 2 = q.a * q.β + 1 := by have := q.sq_eq; rw [hσ] at this; push_cast at this; linarith
  -- `h` vanishes far out
  have hhz : ∀ k : ℤ, (K : ℤ) ≤ |2 * k + 1| → h k = 0 := by
    intro k hk
    have r := (hrel k).2
    rw [(hsupp _ hk).1, (hsupp _ hk).2] at r
    push_cast at r
    have : q.a * (h k : ℤ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · omega
    · exact_mod_cast h1
  set Q : ℕ := K + 1 with hQ
  set c : ℕ → ℕ := fun n => d ((n : ℤ) - 2 * Q) with hc
  set C' : ℕ → ℕ := fun n => D ((n : ℤ) - 2 * Q) with hC'
  -- the telescoping identity
  have htel : ∑ n ∈ range (4 * Q), ((c n : ℝ) - (-1) ^ n * (C' n : ℝ)) * q.β ^ n = 0 := by
    rw [show 4 * Q = 2 * (2 * Q) by ring, cxqud_sum_pairs]
    have hpair : ∀ p : ℕ, ((c (2 * p) : ℝ) - (-1) ^ (2 * p) * (C' (2 * p) : ℝ)) * q.β ^ (2 * p) +
        ((c (2 * p + 1) : ℝ) - (-1) ^ (2 * p + 1) * (C' (2 * p + 1) : ℝ)) * q.β ^ (2 * p + 1) =
        (h ((p : ℤ) - Q) : ℝ) * q.β ^ (2 * p + 2) - (h ((p : ℤ) - Q - 1) : ℝ) * q.β ^ (2 * p) := by
      intro p
      have r := hrel ((p : ℤ) - Q)
      have e1 : (((2 * p : ℕ) : ℤ) - 2 * Q) = 2 * ((p : ℤ) - Q) := by push_cast; ring
      have e2 : (((2 * p + 1 : ℕ) : ℤ) - 2 * Q) = 2 * ((p : ℤ) - Q) + 1 := by push_cast; ring
      simp only [hc, hC', e1, e2]
      have r1 : ((d (2 * ((p : ℤ) - Q)) : ℝ) - D (2 * ((p : ℤ) - Q))) =
          (h ((p : ℤ) - Q) : ℝ) - h ((p : ℤ) - Q - 1) := by exact_mod_cast r.1
      have r2 : ((d (2 * ((p : ℤ) - Q) + 1) : ℝ) + D (2 * ((p : ℤ) - Q) + 1)) =
          q.a * h ((p : ℤ) - Q) := by exact_mod_cast r.2
      rw [Even.neg_one_pow ⟨p, by ring⟩, Odd.neg_one_pow ⟨p, rfl⟩]
      linear_combination q.β ^ (2 * p) * r1 + q.β ^ (2 * p + 1) * r2 -
        (h ((p : ℤ) - Q) : ℝ) * q.β ^ (2 * p) * hsq
    rw [sum_congr rfl fun p _ => hpair p, sum_sub_distrib,
      show 2 * Q = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ' _ (2 * K + 1)]
    have h1 : h (((2 * K + 1 : ℕ) : ℤ) - Q) = 0 := hhz _ (by
      rw [abs_of_nonneg (by push_cast; omega)]; push_cast; omega)
    have h2 : h (((0 : ℕ) : ℤ) - Q - 1) = 0 := hhz _ (by
      rw [abs_of_neg (by push_cast; omega)]; push_cast; omega)
    rw [h1, h2]
    have h3 : ∀ p : ℕ, (h (((p + 1 : ℕ) : ℤ) - Q - 1) : ℝ) * q.β ^ (2 * (p + 1)) =
        (h ((p : ℤ) - Q) : ℝ) * q.β ^ (2 * p + 2) := fun p => by
      rw [show ((p + 1 : ℕ) : ℤ) - Q - 1 = (p : ℤ) - Q by push_cast; ring,
        show 2 * (p + 1) = 2 * p + 2 by ring]
    rw [sum_congr rfl fun p _ => h3 p]
    simp
  -- the element of `𝒪`
  obtain ⟨x, y, hxy, hxy'⟩ := q.pair ((∑ n ∈ range (4 * Q), C (c n : ℤ) * X ^ n) *
    (C q.σ * (C q.a - X)) ^ (2 * Q))
  obtain ⟨hp1, hp2⟩ := q.inv_pow_poly (2 * Q)
  rw [map_mul, hp1] at hxy
  rw [map_mul, hp2] at hxy'
  simp only [map_sum, map_mul, map_pow, aeval_X, map_natCast] at hxy hxy'
  -- the conjugate of the telescoping identity
  have htel' : ∑ n ∈ range (4 * Q), ((c n : ℝ) - (-1) ^ n * (C' n : ℝ)) * q.γ ^ n = 0 := by
    set P : ℤ[X] := ∑ n ∈ range (4 * Q), (C (c n : ℤ) - C ((-1) ^ n * (C' n : ℤ))) * X ^ n
      with hP
    have h0 : aeval q.β P = 0 := by
      rw [← htel]
      simp only [hP, map_sum, map_mul, map_sub, map_pow, aeval_X, eq_intCast, map_natCast,
        map_intCast]
      push_cast; rfl
    have h1 := q.conj P h0
    rw [← h1]
    simp only [hP, map_sum, map_mul, map_sub, map_pow, aeval_X, eq_intCast, map_natCast,
      map_intCast]
    push_cast; rfl
  have hγ : q.γ = -q.β⁻¹ := by rw [q.neg_gamma hσ]; ring
  -- the two values as finite sums
  have hfd : ∑ᶠ i : ℤ, (d i : ℝ) * q.β ^ i =
      ∑ n ∈ range (4 * Q), (d (-(2 * Q : ℤ) + n) : ℝ) * q.β ^ (-(2 * Q : ℤ) + n) :=
    cqf_finsum_eq _ K (fun i hi => by rw [(hsupp i hi).1]; simp) _ _ (by omega) (by push_cast; omega)
  have hfD : ∑ᶠ i : ℤ, (D i : ℝ) * q.β ^ (-i) =
      ∑ n ∈ range (4 * Q), (D (-(2 * Q : ℤ) + n) : ℝ) * q.β ^ (-(-(2 * Q : ℤ) + n)) :=
    cqf_finsum_eq _ K (fun i hi => by rw [(hsupp i hi).2]; simp) _ _ (by omega) (by push_cast; omega)
  have hval1 : ∑ᶠ i : ℤ, (d i : ℝ) * q.β ^ i = cfoldT q x y := by
    rw [hfd]; unfold cfoldT; rw [← hxy, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    simp only [hc]
    rw [show (n : ℤ) - 2 * Q = -(2 * Q : ℤ) + n by ring, zpow_add₀ hb.ne', zpow_neg,
      show (2 * Q : ℤ) = ((2 * Q : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
    field_simp
  have hval2 : ∑ᶠ i : ℤ, (D i : ℝ) * q.β ^ (-i) = cfoldT' q x y := by
    rw [hfD]; unfold cfoldT'; rw [← hxy', hσ]
    have hconj : ∑ n ∈ range (4 * Q), (c n : ℝ) * q.γ ^ n =
        ∑ n ∈ range (4 * Q), (C' n : ℝ) * q.β⁻¹ ^ n := by
      have := htel'
      simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at this
      rw [this]
      refine sum_congr rfl fun n _ => ?_
      have hpm : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [hγ, neg_pow]
      linear_combination ((C' n : ℝ) * q.β⁻¹ ^ n) * hpm
    rw [hconj, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    simp only [hC']
    rw [show (n : ℤ) - 2 * Q = -(2 * Q : ℤ) + n by ring,
      show -(-(2 * Q : ℤ) + n) = ((2 * Q : ℕ) : ℤ) + -(n : ℤ) by push_cast; ring,
      zpow_add₀ hb.ne', zpow_neg, zpow_natCast, zpow_natCast]
    push_cast
    rw [show ((-1 : ℝ) * q.β) ^ (2 * Q) = q.β ^ (2 * Q) by
      rw [mul_pow, pow_mul, neg_one_sq, one_pow, one_mul], inv_pow]
    ring
  -- greedy words
  have hle : ∀ l, d l ≤ ⌊q.β⌋₊ := fun l => hAn ▸ (hd l).1
  have hleg : ∀ l, d l = ⌊q.β⌋₊ → d (l - 1) = 0 := fun l hl => (hd l).2 (hAn ▸ hl)
  set g : ℤ → ℕ := fun l => D (-l) with hg
  have hgle : ∀ l, g l ≤ ⌊q.β⌋₊ := fun l => hAn ▸ (hD (-l)).1
  have hgleg : ∀ l, g l = ⌊q.β⌋₊ → g (l - 1) = 0 := fun l hl => by
    simp only [hg] at hl ⊢
    rw [show -(l - 1) = -l + 1 by ring]
    exact (hD (-l)).2 (hAn ▸ hl)
  have hlo : -(2 * Q : ℤ) ≤ 2 * Q := by omega
  have htailval : ∀ f : ℤ → ℕ, (∀ i, (K : ℤ) ≤ |i| → f i = 0) →
      cqTail q.β f (-(2 * Q : ℤ)) (2 * Q) * q.β ^ (2 * Q : ℤ) = ∑ᶠ i : ℤ, (f i : ℝ) * q.β ^ i := by
    intro f hf
    rw [cqf_finsum_eq _ K (fun i hi => by rw [hf i hi]; simp) (-(2 * Q : ℤ)) (4 * Q) (by omega)
      (by push_cast; omega)]
    unfold cqTail
    rw [show ((2 * Q : ℤ) - -(2 * Q : ℤ)).toNat = 4 * Q by omega, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← zpow_add₀ hb.ne', sub_add_cancel]
  have hgr1 := (cq_greedy_of_tails hβ d (-(2 * Q : ℤ)) (2 * Q) hlo (by omega)
    (fun i hi => (hsupp i (by rcases hi with hi | hi <;>
      [rw [abs_of_neg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega)).1)
    (x := cfoldT q x y) (by rw [htailval d (fun i hi => (hsupp i hi).1), hval1])
    (fun l hl _ => q.cxqud_neg_tails hσ d _ hle hleg l hl)).1
  have hgsupp : ∀ i, (K : ℤ) ≤ |i| → g i = 0 := fun i hi => by
    simp only [hg]; exact (hsupp (-i) (by rw [abs_neg]; exact hi)).2
  have hgval : ∑ᶠ i : ℤ, (g i : ℝ) * q.β ^ i = ∑ᶠ i : ℤ, (D i : ℝ) * q.β ^ (-i) := by
    simp only [hg]
    exact finsum_comp_equiv (Equiv.neg ℤ) (f := fun i : ℤ => (D i : ℝ) * q.β ^ (-i)) |>.symm.trans
      (by simp) |>.symm
  have hgr2 := (cq_greedy_of_tails hβ g (-(2 * Q : ℤ)) (2 * Q) hlo (by omega)
    (fun i hi => hgsupp i (by rcases hi with hi | hi <;>
      [rw [abs_of_neg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega))
    (x := cfoldT' q x y) (by rw [htailval g hgsupp, hgval, hval2])
    (fun l hl _ => q.cxqud_neg_tails hσ g _ hgle hgleg l hl)).1
  refine ⟨x, y, hval1, hval2, hgr1, fun i => ?_⟩
  rw [hgr2]
  simp [hg]

end GelfondSarnak.PisotOrbits
