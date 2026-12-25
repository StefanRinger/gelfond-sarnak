import GelfondSarnak.Pisot.FrameExists
import GelfondSarnak.Pisot.CommonUpper
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Finite expansions and simultaneous finite perturbations (Appendix C, `c:cap-reset`,
`c:simultaneous-finiteness`)

* `FinExp β x`: `x` has a finite greedy `β`-expansion, i.e. `x = val(l)/β^e` for a legal digit
  word `l` (read high first from the cap `1`). Legal words are exactly the greedy expansions:
  the greedy digits of `val(l)/β^{|l|}` are `l` with remainder `0` (`greedy_of_legal`).
* Lemma `c:cap-reset`, last assertion: "Adding a sufficiently small element of `Fin(β)` to any
  fixed finite list of finite expansions preserves finiteness" (`finExp_add_small`,
  `finExp_add_small_list`).
* `WeakFiniteness`, proved in `Barge/Main.lean` (Barge 2018, Corollary 17, the weakly finitary
  conclusion for Pisot numbers; Paper, Appendix C before `c:simultaneous-finiteness`): for
  `z ∈ ℤ[1/β]`, `z ≥ 0`, and `ε > 0` there is `t ∈ Fin(β) ∩ [0, ε)` with `z + t ∈ Fin(β)`.
* Lemma `c:simultaneous-finiteness`, proved from it (`simultaneousFiniteness_of`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ}

/-! ### Horner values -/

theorem hornerR_append' (β : ℝ) (l m : List ℕ) :
    hornerR β (l ++ m) = hornerR β l * β ^ m.length + hornerR β m := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m d ih =>
    rw [← List.append_assoc, hornerR_append, ih, hornerR_append, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem hornerR_replicate_zero (β : ℝ) (a : ℕ) : hornerR β (List.replicate a 0) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ', hornerR_append, ih]; simp

/-! ### Legal words are greedy expansions -/

/-- A legal word fits below its cap: `val(w) + cap ≤ β^{|w|} c`. -/
theorem hornerR_add_capAfter_le (hβ : 0 ≤ β) : ∀ (w : List ℕ) (c : ℝ), LegalFrom β c w →
    hornerR β w + capAfter β c w ≤ β ^ w.length * c
  | [], c, _ => by simp [capAfter_nil]
  | j :: w, c, h => by
      rw [hornerR_cons, capAfter_cons, List.length_cons, pow_succ]
      have ih := hornerR_add_capAfter_le hβ w _ h.2
      have hc : capStep β c j ≤ β * c - j := min_le_right _ _
      have hp : 0 ≤ β ^ w.length := pow_nonneg hβ _
      have := mul_le_mul_of_nonneg_left hc hp
      nlinarith

/-- Paper, Appendix C, `c:cap-reset` (completion intervals): a word legal from the cap `c ≤ 1`
is the beginning of the greedy expansion of every `s ≥ 0` with
`β^{|w|} s − val(w) ∈ [0, cap after w)`, and the remainder is `β^{|w|} s − val(w)`. -/
theorem greedy_of_legal (hβ : 1 < β) : ∀ (w : List ℕ) (c s : ℝ), 0 ≤ s → c ≤ 1 →
    LegalFrom β c w → 0 ≤ β ^ w.length * s - hornerR β w →
    β ^ w.length * s - hornerR β w < capAfter β c w →
    (∀ k (hk : k < w.length), dg β s k = w.get ⟨k, hk⟩) ∧
      (betaMap β)^[w.length] s = β ^ w.length * s - hornerR β w
  | [], _, _, _, _, _, _, _ => by simp
  | j :: w, c, s, hs, hc1, h, h0, h1 => by
      have hβ0 : 0 ≤ β := by linarith
      rw [hornerR_cons, List.length_cons, pow_succ] at h0 h1
      rw [capAfter_cons] at h1
      set s' := β * s - j with hs'
      have hp : 0 < β ^ w.length := pow_pos (by linarith) _
      have hle := hornerR_add_capAfter_le hβ0 w _ h.2
      have hnn := hornerR_nonneg hβ0 w
      have hcap := capStep_mem h.1
      have e1 : β ^ w.length * β * s - (j * β ^ w.length + hornerR β w) =
          β ^ w.length * s' - hornerR β w := by rw [hs']; ring
      rw [e1] at h0 h1
      have hs'0 : 0 ≤ s' := by
        by_contra hneg
        push Not at hneg
        have : β ^ w.length * s' < 0 := mul_neg_of_pos_of_neg hp hneg
        linarith
      have hs'1 : s' < 1 := by
        have h2 : β ^ w.length * s' < β ^ w.length * capStep β c j := by linarith
        have h3 := lt_of_mul_lt_mul_left h2 hp.le
        linarith [hcap.2]
      have hfl : ⌊β * s⌋₊ = j := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor <;> linarith
      have hT : betaMap β s = s' := by
        have := mul_eq_floor_add_betaMap hβ0 hs
        rw [hfl] at this
        linarith
      obtain ⟨ih1, ih2⟩ := greedy_of_legal hβ w _ s' hs'0 hcap.2 h.2 h0 h1
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => exact hfl
        | succ k =>
          rw [dg_succ, hT]
          exact ih1 k (by simpa using hk)
      · show (betaMap β)^[w.length + 1] s = β ^ (w.length + 1) * s - hornerR β (j :: w)
        rw [Function.iterate_succ_apply, hT, ih2, hs', hornerR_cons, pow_succ]
        ring

/-! ### Finite expansions -/

/-- `x` has a finite greedy `β`-expansion: `x = val(l)/β^e` for a legal word `l`
(by `greedy_of_legal`, `l` is then the greedy expansion of `x/β^{|l|−e}` with remainder zero). -/
def FinExp (β x : ℝ) : Prop := ∃ (l : List ℕ) (e : ℕ), Legal β l ∧ x = hornerR β l / β ^ e

theorem finExp_zero (β : ℝ) : FinExp β 0 := ⟨[], 0, trivial, by simp⟩

theorem FinExp.nonneg (hβ : 0 ≤ β) {x : ℝ} (h : FinExp β x) : 0 ≤ x := by
  obtain ⟨l, e, -, rfl⟩ := h
  exact div_nonneg (hornerR_nonneg hβ l) (pow_nonneg hβ e)

theorem finExp_pow_inv (hβ : 1 < β) (a : ℕ) : FinExp β (1 / β ^ a) :=
  ⟨[1], a, ⟨by simpa using hβ, trivial⟩, by simp [hornerR]⟩

/-- Leading zeros can be removed from a legal word. -/
theorem exists_strip (hβ : 1 < β) : ∀ u : List ℕ, Legal β u →
    ∃ u' : List ℕ, Legal β u' ∧ hornerR β u' = hornerR β u ∧
      (u' = [] ∨ β ^ (u'.length - 1) ≤ hornerR β u')
  | [], _ => ⟨[], trivial, rfl, Or.inl rfl⟩
  | d :: u, h => by
      by_cases hd : d = 0
      · subst hd
        have h1 : capStep β 1 0 = 1 := by simp [capStep]; linarith
        have hu : Legal β u := by
          have := h.2
          rw [h1] at this
          exact this
        obtain ⟨u', hu', hval, hlead⟩ := exists_strip hβ u hu
        exact ⟨u', hu', by rw [hval, hornerR_cons]; simp, hlead⟩
      · refine ⟨d :: u, h, rfl, Or.inr ?_⟩
        rw [hornerR_cons, List.length_cons, Nat.add_sub_cancel]
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
        have := hornerR_nonneg (by linarith : (0 : ℝ) ≤ β) u
        have hp : 0 ≤ β ^ u.length := pow_nonneg (by linarith) _
        nlinarith

/-- Paper, Appendix C, Lemma `c:cap-reset`, last assertion: adding a sufficiently small element
of `Fin(β)` to a finite expansion keeps it finite (the new word lies below a zero separator). -/
theorem finExp_add_small (hP : IsPisot β) {x : ℝ} (hx : FinExp β x) :
    ∃ η > 0, ∀ t, FinExp β t → t < η → FinExp β (x + t) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨l, e, hl, rfl⟩ := hx
  refine ⟨1 / β ^ (e + g0 β + 1), by positivity, fun t ht htη => ?_⟩
  obtain ⟨u, f, hu, rfl⟩ := ht
  obtain ⟨u', hu', hval, hlead⟩ := exists_strip hβ u hu
  rw [← hval] at htη ⊢
  rcases hlead with rfl | hlead
  · rw [show hornerR β [] = 0 from rfl, zero_div, add_zero]
    exact ⟨l, e, hl, rfl⟩
  have hpf : 0 < β ^ f := pow_pos hβ0 _
  -- the length condition `|u'| + e + g₀ < f`
  have hlen : u'.length + e + g0 β < f + 1 := by
    have h1 : hornerR β u' < β ^ f / β ^ (e + g0 β + 1) := by
      rw [div_lt_iff₀ hpf] at htη
      rw [lt_div_iff₀ (by positivity)]
      calc hornerR β u' * β ^ (e + g0 β + 1) < 1 / β ^ (e + g0 β + 1) * β ^ f *
            β ^ (e + g0 β + 1) := by
            exact mul_lt_mul_of_pos_right htη (by positivity)
        _ = β ^ f := by field_simp
    have h2 : β ^ (u'.length - 1) < β ^ f / β ^ (e + g0 β + 1) := lt_of_le_of_lt hlead h1
    rw [lt_div_iff₀ (by positivity), ← pow_add] at h2
    have h3 := (pow_lt_pow_iff_right₀ hβ).1 h2
    have : 1 ≤ u'.length := by
      rcases Nat.eq_zero_or_pos u'.length with h0 | h0
      · rw [List.length_eq_zero_iff] at h0
        subst h0
        simp at hlead
        linarith [pow_pos hβ0 0]
      · exact h0
    omega
  obtain ⟨a, ha⟩ : ∃ a, a = f - e - u'.length := ⟨_, rfl⟩
  have hag : g0 β ≤ a := by omega
  refine ⟨l ++ List.replicate a 0 ++ u', f, ?_, ?_⟩
  · -- legality: `l`, then `0^a` resets the cap to `1`, then `u'`
    have hc := capAfter_mem_caps (one_mem_caps β) hl
    obtain ⟨hc0, hc1⟩ := caps_mem hc
    unfold Legal
    rw [List.append_assoc, legalFrom_append, legalFrom_append]
    refine ⟨hl, legalFrom_zeros hβ0 hc0 a, ?_⟩
    rw [capAfter_zeros hβ.le hc0.le hc1]
    have : 1 ≤ β ^ a * capAfter β 1 l := by
      have hg := g0_spec hP _ hc
      have : β ^ g0 β ≤ β ^ a := pow_le_pow_right₀ hβ.le hag
      nlinarith
    rw [min_eq_left this]
    exact hu'
  · rw [hornerR_append', hornerR_append', hornerR_replicate_zero, List.length_replicate]
    have hfe : f = e + (a + u'.length) := by omega
    rw [hfe, pow_add]
    field_simp
    ring

/-- The threshold of `finExp_add_small` for a finite list at once. -/
theorem finExp_add_small_list (hP : IsPisot β) (xs : List ℝ) (hxs : ∀ x ∈ xs, FinExp β x) :
    ∃ η > 0, ∀ t, FinExp β t → t < η → ∀ x ∈ xs, FinExp β (x + t) := by
  induction xs with
  | nil => exact ⟨1, one_pos, fun _ _ _ _ hx => absurd hx (List.not_mem_nil)⟩
  | cons x xs ih =>
    obtain ⟨η₁, hη₁, h₁⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    obtain ⟨η₂, hη₂, h₂⟩ := finExp_add_small hP (hxs x List.mem_cons_self)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t ht htη y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h₂ t ht (lt_of_lt_of_le htη (min_le_right _ _))
    · exact h₁ t ht (lt_of_lt_of_le htη (min_le_left _ _)) y hy

/-! ### `ℤ[1/β]` -/

/-- The ring `ℤ[1/β] ⊆ ℝ`. -/
def ZInv (β : ℝ) : Subalgebra ℤ ℝ := Algebra.adjoin ℤ {β⁻¹}

theorem inv_mem_zinv (β : ℝ) : β⁻¹ ∈ ZInv β := Algebra.subset_adjoin rfl

/-- For an algebraic integer `β ≠ 0`, `β ∈ ℤ[1/β]` (divide the monic minimal polynomial by
`β^{d−1}`). -/
theorem mem_zinv_self (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) : β ∈ ZInv β := by
  classical
  set f := minpoly ℤ β with hf
  have hmon : f.Monic := minpoly.monic hβ
  have hroot : Polynomial.aeval β f = 0 := minpoly.aeval ℤ β
  set d := f.natDegree with hd
  have hdpos : 0 < d := minpoly.natDegree_pos hβ
  -- `β^d = −∑_{i<d} a_i β^i`
  have hsum : Polynomial.aeval β f = β ^ d + ∑ i ∈ Finset.range d, (f.coeff i : ℝ) * β ^ i := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hd, hmon.coeff_natDegree]
    simp only [zsmul_eq_mul, Int.cast_one, one_mul]
    ring
  have h1 : β ^ d = -∑ i ∈ Finset.range d, (f.coeff i : ℝ) * β ^ i := by
    rw [hsum] at hroot; linarith
  have h3 : ∀ i ∈ Finset.range d, (f.coeff i : ℝ) * (β⁻¹) ^ (d - 1 - i) =
      (f.coeff i : ℝ) * β ^ i * (β ^ (d - 1))⁻¹ := by
    intro i hi
    have hi' : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
    obtain ⟨k, hk⟩ : ∃ k, k = d - 1 - i := ⟨_, rfl⟩
    have hdk : d - 1 = k + i := by omega
    rw [← hk, hdk, pow_add]
    field_simp
    rw [div_pow, one_pow, mul_assoc, one_div_mul_cancel (pow_ne_zero _ hβ0), mul_one]
  have hpow : β ^ d = β ^ (d - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hdpos]
  have key : -∑ i ∈ Finset.range d, (f.coeff i : ℝ) * (β⁻¹) ^ (d - 1 - i) = β := by
    rw [Finset.sum_congr rfl h3, ← Finset.sum_mul]
    have hsum' : ∑ i ∈ Finset.range d, (f.coeff i : ℝ) * β ^ i = -β ^ d := by linarith [h1]
    rw [hsum', neg_mul, neg_neg, hpow]
    field_simp
  have hmem : -∑ i ∈ Finset.range d, (f.coeff i : ℝ) * (β⁻¹) ^ (d - 1 - i) ∈ ZInv β :=
    Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      (Subalgebra.intCast_mem _ _) (Subalgebra.pow_mem _ (inv_mem_zinv β) _))
  rwa [key] at hmem

theorem hornerR_mem_zinv (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) (l : List ℕ) :
    hornerR β l ∈ ZInv β := by
  induction l using List.reverseRecOn with
  | nil => exact Subalgebra.zero_mem _
  | append_singleton l d ih =>
    rw [hornerR_append]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (mem_zinv_self hβ hβ0) ih)
      (Subalgebra.natCast_mem _ d)

theorem FinExp.mem_zinv (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) {x : ℝ} (h : FinExp β x) :
    x ∈ ZInv β := by
  obtain ⟨l, e, -, rfl⟩ := h
  rw [div_eq_mul_inv, ← inv_pow]
  exact Subalgebra.mul_mem _ (hornerR_mem_zinv hβ hβ0 l)
    (Subalgebra.pow_mem _ (inv_mem_zinv β) _)

/-! ### Weak finiteness and simultaneous finite perturbations -/

/-- Statement, proved as `Barge.weakFiniteness_holds` in `Barge/Main.lean` (M. Barge, *The Pisot
conjecture for β-substitutions*, Ergodic Theory Dynam. Systems 38 (2018), Corollary 17, the
weakly finitary conclusion; Paper, Appendix C before Lemma `c:simultaneous-finiteness`: "the
weak finiteness theorem for Pisot numbers: for `z ∈ ℤ[1/β]_{≥0}` and `ε > 0` there is
`t ∈ Fin(β) ∩ [0, ε)` with `z + t ∈ Fin(β)`"). -/
def WeakFiniteness : Prop :=
  ∀ β : ℝ, IsPisot β → ∀ z ∈ ZInv β, 0 ≤ z → ∀ ε : ℝ, 0 < ε →
    ∃ t : ℝ, FinExp β t ∧ 0 ≤ t ∧ t < ε ∧ FinExp β (z + t)

/-- Paper, Appendix C, Lemma `c:simultaneous-finiteness` (without the final positivity):
for finitely many `z_i ∈ ℤ[1/β]_{≥0}` and `ε > 0` there is `t ∈ Fin(β) ∩ [0, ε)` such that
every `z_i + t` has a finite expansion. -/
theorem simultaneous_nonneg (hW : WeakFiniteness) (hP : IsPisot β) :
    ∀ (zs : List ℝ), (∀ z ∈ zs, z ∈ ZInv β ∧ 0 ≤ z) → ∀ ε : ℝ, 0 < ε →
      ∃ t : ℝ, FinExp β t ∧ 0 ≤ t ∧ t < ε ∧ ∀ z ∈ zs, FinExp β (z + t) := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  intro zs
  induction zs with
  | nil => exact fun _ ε hε => ⟨0, finExp_zero β, le_rfl, hε, fun _ h => absurd h List.not_mem_nil⟩
  | cons z zs ih =>
    intro hzs ε hε
    obtain ⟨t₀, ht₀, ht₀0, ht₀ε, hzs₀⟩ :=
      ih (fun y hy => hzs y (List.mem_cons_of_mem _ hy)) (ε / 2) (by linarith)
    obtain ⟨η, hη, hsmall⟩ := finExp_add_small_list hP (t₀ :: zs.map (· + t₀)) (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ht₀
      · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hy
        exact hzs₀ z' hz')
    have hz := hzs z List.mem_cons_self
    obtain ⟨s, hs, hs0, hsε, hzs⟩ := hW β hP (z + t₀)
      (Subalgebra.add_mem _ hz.1 (ht₀.mem_zinv hP.1 hβ0)) (by linarith [hz.2])
      (min (ε / 2) η) (lt_min (by linarith) hη)
    have hsη : s < η := lt_of_lt_of_le hsε (min_le_right _ _)
    refine ⟨t₀ + s, hsmall s hs hsη t₀ List.mem_cons_self, by linarith,
      by linarith [min_le_left (ε / 2) η], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [← add_assoc]; exact hzs
    · have := hsmall s hs hsη (y + t₀) (List.mem_cons_of_mem _ (List.mem_map_of_mem hy))
      rwa [add_assoc] at this

/-- Paper, Appendix C, Lemma `c:simultaneous-finiteness`: for finitely many
`z_i ∈ ℤ[1/β]_{≥0}` and every `ε > 0` there is `0 < t < ε` such that `t` and every `z_i + t` have
finite greedy expansions. -/
theorem simultaneousFiniteness_of (hW : WeakFiniteness) (hP : IsPisot β) (zs : List ℝ)
    (hzs : ∀ z ∈ zs, z ∈ ZInv β ∧ 0 ≤ z) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ FinExp β t ∧ ∀ z ∈ zs, FinExp β (z + t) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨t₀, ht₀, ht₀0, ht₀ε, hzs₀⟩ := simultaneous_nonneg hW hP zs hzs (ε / 2) (by linarith)
  obtain ⟨η, hη, hsmall⟩ := finExp_add_small_list hP (t₀ :: zs.map (· + t₀)) (by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ht₀
    · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hy
      exact hzs₀ z' hz')
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (1 / min (ε / 2) η) hβ
  have hm : 0 < min (ε / 2) η := lt_min (by linarith) hη
  have hpa : 0 < β ^ a := pow_pos (by linarith) _
  have hs : 1 / β ^ a < min (ε / 2) η := by
    rw [div_lt_iff₀ hpa]
    rw [div_lt_iff₀ hm] at ha
    linarith [mul_comm (min (ε / 2) η) (β ^ a)]
  have hsη : 1 / β ^ a < η := lt_of_lt_of_le hs (min_le_right _ _)
  have hsε : 1 / β ^ a < ε / 2 := lt_of_lt_of_le hs (min_le_left _ _)
  refine ⟨t₀ + 1 / β ^ a, by positivity, by linarith,
    hsmall _ (finExp_pow_inv hβ a) hsη t₀ List.mem_cons_self, fun y hy => ?_⟩
  have := hsmall _ (finExp_pow_inv hβ a) hsη (y + t₀) (List.mem_cons_of_mem _
    (List.mem_map_of_mem hy))
  rwa [add_assoc] at this

end

end GelfondSarnak.Pisot
