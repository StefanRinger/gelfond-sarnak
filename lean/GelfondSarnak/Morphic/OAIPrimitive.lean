import GelfondSarnak.Morphic.OAIDensity

/-!
# Structure of primitive specifications: OAI Lemma 13.5

OAI, Lemma 13.5 (Prime intervals and the last constant block). For a primitive specification
with edge labels `e₁, …, e_m`, extra prime `p` and suffix ending at `m`:
1. for every edge prime `q`, the indices `i` with `q ∣ e_i` form an interval;
2. the final maximal constant block `e_b = ⋯ = e_m` has `b > 1` and constant signs, there is a
   prime `r ∣ e_b` with `r ∤ e_{b−1}`, every such `r` occurs only in the constant tail, and its
   coefficient in the suffix displacement is nonzero modulo `p`;
3. if `q` occurs before `b`, its coefficient in `z_{b−1} − z_0` is nonzero modulo `r`.

Lean conventions (0-based, see `OAISpec.lean`): edges `0, …, m−1`, edge `k` joins `z_k` and
`z_{k+1}`; the final constant block is `[b₀, m)` with `b₀ = tailStart` (the paper's `b − 1`);
the suffix displacement is `z_m − z_{i0}`. The coefficient of a prime `q` in the displacement of
the edges `K` is `coefIn h σ q K = ∑_{k∈K, q ∣ e_k} ε_k h e_k/q` ("coefficients here are obtained
by fixing all other distinct prime values; squarefreeness makes each displacement linear in the
prime being varied"). The hypotheses `h < p` and `L < p` hold for large `B` because `p > P₀`
("`p > h, L`").
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

namespace PathSpec

variable (h : ℕ) {B : ℝ} {L : ℕ} {D : Finset ℕ}

@[simp] theorem sub_i0 (σ : PathSpec) (a b : ℕ) (rev : Bool) (p' i0' : ℕ) :
    (σ.sub a b rev p' i0').i0 = i0' := by
  unfold sub; cases rev <;> rfl

/-- The offsets of a forward subpath. -/
theorem sub_off_fwd (σ : PathSpec) (a b : ℕ) (p' i0' : ℕ) (j : ℕ) :
    (σ.sub a b false p' i0').off h j = σ.off h (a + j) - σ.off h a := by
  have := off_sub h σ a b false p' i0' j
  unfold sub off at *
  simp only [Bool.false_eq_true, ↓reduceIte] at *
  rw [pathOff_shift]

/-- The offsets of a reversed subpath. -/
theorem sub_off_rev (σ : PathSpec) (a b : ℕ) (p' i0' : ℕ) {j : ℕ} (hj : j ≤ b) :
    (σ.sub a b true p' i0').off h j = σ.off h (b - j) - σ.off h b := by
  have := off_sub h σ a b true p' i0' j hj
  simp only [subStart, ↓reduceIte] at this
  linarith

/-- Validity of a subpath specification with an extra prime from `S`. -/
theorem sub_valid {σ : PathSpec} (hV : σ.Valid h B L D) {a b : ℕ} (hab : a < b) (hb : b ≤ σ.m)
    (rev : Bool) {p' i0' : ℕ} (hp'S : p' ∈ bandSet B)
    (hp'l : ∀ i < b - a, ¬ p' ∣ (σ.sub a b rev p' i0').lab i) (hi0' : i0' < b - a)
    (hdiv : (p' : ℤ) ∣ (σ.sub a b rev p' i0').off h (b - a) -
      (σ.sub a b rev p' i0').off h i0') :
    (σ.sub a b rev p' i0').Valid h B L D := by
  obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := hV
  have hidx : ∀ j ≤ b - a, (if rev then b - j else a + j) ≤ σ.m := fun j hj => by
    split_ifs <;> omega
  refine ⟨by rw [sub_m]; omega, by rw [sub_m]; omega, fun i hi => ?_, fun j hj k hk hjk => ?_,
    by rw [sub_p]; exact hp'S, by rw [sub_p, sub_m]; exact hp'l, by rw [sub_i0, sub_m]; exact hi0',
    by rw [sub_p, sub_i0, sub_m]; exact hdiv⟩
  · rw [sub_m] at hi
    rw [sub_lab]
    exact h3 _ (by split_ifs <;> omega)
  · rw [sub_m] at hj hk
    have e1 := off_sub h σ a b rev p' i0' j (by omega)
    have e2 := off_sub h σ a b rev p' i0' k (by omega)
    rw [hjk] at e1
    have := h4 _ (hidx j hj) _ (hidx k hk) (e1.symm.trans e2)
    split_ifs at this <;> omega

/-- Adjacent qualifying edges sharing a prime have active endpoints: if `q ∣ e_k` then
`q ∣ x + z_{k+1}`. -/
theorem qual_dvd_next {σ : PathSpec} {x : ℤ} (hx : σ.Qual h x) {q k : ℕ} (hk : k < σ.m)
    (hqk : q ∣ σ.lab k) : (q : ℤ) ∣ x + σ.off h (k + 1) := by
  have h1 : (q : ℤ) ∣ x + σ.off h k := (Int.natCast_dvd_natCast.2 hqk).trans (hx.2 k hk)
  have h2 : (q : ℤ) ∣ σ.off h (k + 1) - σ.off h k :=
    (Int.natCast_dvd_natCast.2 hqk).trans (lab_dvd_pathOff_step h σ.sgn σ.lab k)
  have := dvd_add h1 h2
  rwa [show x + σ.off h k + (σ.off h (k + 1) - σ.off h k) = x + σ.off h (k + 1) by ring] at this

theorem qual_dvd_cur {σ : PathSpec} {x : ℤ} (hx : σ.Qual h x) {q k : ℕ} (hk : k < σ.m)
    (hqk : q ∣ σ.lab k) : (q : ℤ) ∣ x + σ.off h k :=
  (Int.natCast_dvd_natCast.2 hqk).trans (hx.2 k hk)

theorem mem_supp_of_dvd_lab (hD0 : ∀ d ∈ D, d ≠ 0) {σ : PathSpec} (hV : σ.Valid h B L D)
    {q k : ℕ} (hq : q.Prime) (hk : k < σ.m) (hqk : q ∣ σ.lab k) : q ∈ σ.supp :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk,
    Nat.mem_primeFactors.2 ⟨hq, hqk, hD0 _ (hV.2.2.1 k hk)⟩⟩)

theorem mem_bandSet_of_dvd_lab (hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hD0 : ∀ d ∈ D, d ≠ 0) {σ : PathSpec} (hV : σ.Valid h B L D) {q k : ℕ} (hq : q.Prime)
    (hk : k < σ.m) (hqk : q ∣ σ.lab k) : q ∈ bandSet B :=
  hDS _ (hV.2.2.1 k hk) (Nat.mem_primeFactors.2 ⟨hq, hqk, hD0 _ (hV.2.2.1 k hk)⟩)

/-- Lemma 13.5, part 1: for every edge prime `q` of a primitive specification, the indices `i`
with `q ∣ e_i` form an interval. -/
theorem lab_interval (hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (hD0 : ∀ d ∈ D, d ≠ 0)
    {σ : PathSpec} (hV : σ.Valid h B L D) (hP : σ.Primitive h B L D) {q : ℕ} (hq : q.Prime)
    {i k j : ℕ} (hik : i < k) (hkj : k < j) (hjm : j < σ.m) (hqi : q ∣ σ.lab i)
    (hqj : q ∣ σ.lab j) : q ∣ σ.lab k := by
  by_contra hqk
  obtain ⟨x, hx⟩ := hP.1
  set I := (Finset.range k).filter (fun t => q ∣ σ.lab t) with hI
  set J := (Finset.Ioo k σ.m).filter (fun t => q ∣ σ.lab t) with hJ
  have hIne : I.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hik, hqi⟩⟩
  have hJne : J.Nonempty := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hkj, hjm⟩, hqj⟩⟩
  set i' := I.max' hIne with hi'
  set j' := J.min' hJne with hj'
  have hi'I := Finset.mem_filter.1 (I.max'_mem hIne)
  have hj'J := Finset.mem_filter.1 (J.min'_mem hJne)
  rw [← hi'] at hi'I
  rw [← hj'] at hj'J
  have hi'k : i' < k := Finset.mem_range.1 hi'I.1
  have hkj' : k < j' := (Finset.mem_Ioo.1 hj'J.1).1
  have hj'm : j' < σ.m := (Finset.mem_Ioo.1 hj'J.1).2
  have hfree : ∀ t, i' < t → t < j' → ¬ q ∣ σ.lab t := by
    intro t ht1 ht2 hqt
    rcases lt_trichotomy t k with htk | rfl | htk
    · have : t ∈ I := Finset.mem_filter.2 ⟨Finset.mem_range.2 htk, hqt⟩
      have := I.le_max' t this
      rw [← hi'] at this; omega
    · exact hqk hqt
    · have : t ∈ J := Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨htk, by omega⟩, hqt⟩
      have := J.min'_le t this
      rw [← hj'] at this; omega
  have hqS : q ∈ σ.supp := mem_supp_of_dvd_lab h hD0 hV hq (by omega) hi'I.2
  have hab : i' + 1 < j' := by omega
  refine hP.2 x hx (i' + 1) j' false q 0 hab hj'm.le (by omega) hqS ?_ ?_
  · refine sub_valid h hV hab hj'm.le false (mem_bandSet_of_dvd_lab h hDS hD0 hV hq (by omega)
      hi'I.2) (fun t ht => ?_) (by omega) ?_
    · rw [sub_lab]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hfree _ (by omega) (by omega)
    · rw [sub_off_fwd, sub_off_fwd, Nat.add_sub_cancel' (by omega : i' + 1 ≤ j')]
      have e1 := qual_dvd_cur h hx hj'm hj'J.2
      have e2 := qual_dvd_next h hx (by omega : i' < σ.m) hi'I.2
      have := dvd_sub e1 e2
      rw [show x + σ.off h j' - (x + σ.off h (i' + 1)) = σ.off h j' - σ.off h (i' + 1) by ring]
        at this
      simpa using this
  · refine ⟨?_, sub_edge_qual h σ hx hab hj'm.le false q 0⟩
    rw [sub_p]
    simp only [subStart, Bool.false_eq_true, ↓reduceIte]
    exact qual_dvd_next h hx (by omega : i' < σ.m) hi'I.2

/-- Signs are constant on a constant block: an adjacent change of sign would repeat a vertex. -/
theorem sgn_eq_of_lab_eq {σ : PathSpec} (hV : σ.Valid h B L D) {k : ℕ} (hk : k + 1 < σ.m)
    (hl : σ.lab k = σ.lab (k + 1)) : σ.sgn k = σ.sgn (k + 1) := by
  by_contra hs
  have hs' : σ.sgn (k + 1) = !σ.sgn k := by cases h1 : σ.sgn k <;> cases h2 : σ.sgn (k + 1) <;>
    simp_all
  have : σ.off h (k + 2) = σ.off h k := by
    unfold off
    rw [pathOff_succ, pathOff_succ, hs', oaiSgn_not, ← hl]
    ring
  have := hV.2.2.2.1 (k + 2) (by omega) k (by omega) this
  omega

/-- The first index of the final maximal constant block. -/
def tailStart (σ : PathSpec) : ℕ :=
  Nat.find (⟨σ.m - 1, fun k hk1 hk2 => by rw [show k = σ.m - 1 by omega]⟩ :
    ∃ b, ∀ k, b ≤ k → k < σ.m → σ.lab k = σ.lab (σ.m - 1))

theorem tailStart_spec (σ : PathSpec) :
    ∀ k, σ.tailStart ≤ k → k < σ.m → σ.lab k = σ.lab (σ.m - 1) :=
  Nat.find_spec (⟨σ.m - 1, fun k hk1 hk2 => by rw [show k = σ.m - 1 by omega]⟩ :
    ∃ b, ∀ k, b ≤ k → k < σ.m → σ.lab k = σ.lab (σ.m - 1))

theorem tailStart_le (σ : PathSpec) : σ.tailStart ≤ σ.m - 1 :=
  Nat.find_min' _ fun k hk1 hk2 => by rw [show k = σ.m - 1 by omega]

theorem lab_tailStart_pred_ne (σ : PathSpec) (hpos : 0 < σ.tailStart) :
    σ.lab (σ.tailStart - 1) ≠ σ.lab (σ.m - 1) := by
  intro heq
  have hmin := Nat.find_min (⟨σ.m - 1, fun k hk1 hk2 => by rw [show k = σ.m - 1 by omega]⟩ :
    ∃ b, ∀ k, b ≤ k → k < σ.m → σ.lab k = σ.lab (σ.m - 1)) (show σ.tailStart - 1 < σ.tailStart
      by omega)
  apply hmin
  intro k hk1 hk2
  rcases Nat.eq_or_lt_of_le hk1 with hk | hk
  · rw [← hk]; exact heq
  · exact tailStart_spec σ k (by unfold tailStart at hk ⊢; omega) hk2

/-- The signs are constant on the final constant block. -/
theorem sgn_tail {σ : PathSpec} (hV : σ.Valid h B L D) :
    ∀ k, σ.tailStart ≤ k → k < σ.m → σ.sgn k = σ.sgn (σ.m - 1) := by
  intro k hk1 hk2
  induction hd : σ.m - 1 - k generalizing k with
  | zero => rw [show k = σ.m - 1 by omega]
  | succ n ih =>
    have hstep : σ.sgn k = σ.sgn (k + 1) := by
      refine sgn_eq_of_lab_eq h hV (by omega) ?_
      rw [tailStart_spec σ k hk1 hk2, tailStart_spec σ (k + 1) (by omega) (by omega)]
    rw [hstep]
    exact ih (k + 1) (by omega) (by omega) (by omega)

/-- `z_j − z_i = ∑_{i ≤ k < j} ε_k h e_k`. -/
theorem off_sub_eq_sum (σ : PathSpec) {i j : ℕ} (hij : i ≤ j) :
    σ.off h j - σ.off h i =
      ∑ k ∈ Finset.Ico i j, oaiSgn (σ.sgn k) * (h : ℤ) * (σ.lab k : ℤ) := by
  unfold off pathOff
  rw [Finset.sum_Ico_eq_sub _ hij]

/-- A prime `p` dividing a product of naturals `c h e` divides a factor. -/
theorem not_dvd_mul3 {p c h e : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c) (hh : ¬ p ∣ h)
    (he : ¬ p ∣ e) (s : Bool) : ¬ (p : ℤ) ∣ (c : ℤ) * (oaiSgn s * h * e) := by
  intro hdvd
  have : (p : ℤ) ∣ ((c * h * e : ℕ) : ℤ) := by
    have h2 : ((c * h * e : ℕ) : ℤ) = oaiSgn s * ((c : ℤ) * (oaiSgn s * h * e)) := by
      push_cast
      have := oaiSgn_mul_self s
      linear_combination (c : ℤ) * h * e * this.symm
    rw [h2]
    exact dvd_mul_of_dvd_right hdvd _
  rw [Int.natCast_dvd_natCast] at this
  rcases (Nat.Prime.dvd_mul hp).1 this with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact hc h2
    · exact hh h2
  · exact he h1

/-- Lemma 13.5, part 2: `b > 1`, i.e. the final constant block is not the whole path
(`tailStart > 0`). -/
theorem tailStart_pos {σ : PathSpec} (hV : σ.Valid h B L D) (hh : 0 < h) (hph : h < σ.p)
    (hpL : L < σ.p) : 0 < σ.tailStart := by
  by_contra h0
  have h0' : σ.tailStart = 0 := by omega
  have hp : σ.p.Prime := bandSet_prime hV.2.2.2.2.1
  have h2 := hV.2.1
  have h6 := hV.2.2.2.2.2.1
  have h7 := hV.2.2.2.2.2.2.1
  have h8 := hV.2.2.2.2.2.2.2
  set e := σ.lab (σ.m - 1)
  set s := σ.sgn (σ.m - 1)
  have hsum : σ.off h σ.m - σ.off h σ.i0 =
      ((σ.m - σ.i0 : ℕ) : ℤ) * (oaiSgn s * h * e) := by
    rw [off_sub_eq_sum h σ h7.le]
    rw [Finset.sum_congr rfl fun k hk => by
      have hk' := Finset.mem_Ico.1 hk
      rw [sgn_tail h hV k (by omega) hk'.2, tailStart_spec σ k (by omega) hk'.2]]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsum] at h8
  refine not_dvd_mul3 hp (fun hd => ?_) (fun hd => ?_) (h6 _ (by omega)) s h8
  · have := Nat.le_of_dvd (by omega) hd; omega
  · have := Nat.le_of_dvd hh hd; omega

/-- Lemma 13.5, part 2: there is a prime `r ∣ e_b` with `r ∤ e_{b−1}` ("the unequal squarefree
labels `e_b, e_{b−1}` lie in one bin of ratio less than 2"). -/
theorem exists_tail_prime (hsq : ∀ d ∈ D, Squarefree d) (hD0 : ∀ d ∈ D, d ≠ 0)
    (hbin : ∀ d ∈ D, ∀ d' ∈ D, d < 2 * d') {σ : PathSpec} (hV : σ.Valid h B L D)
    (hpos : 0 < σ.tailStart) :
    ∃ r, r.Prime ∧ r ∣ σ.lab σ.tailStart ∧ ¬ r ∣ σ.lab (σ.tailStart - 1) := by
  by_contra hno
  push Not at hno
  have hm : σ.tailStart < σ.m := by have := tailStart_le σ; have := hV.1; omega
  have hb : σ.lab σ.tailStart ∈ D := hV.2.2.1 _ hm
  have hb1 : σ.lab (σ.tailStart - 1) ∈ D := hV.2.2.1 _ (by omega)
  have hdvd : σ.lab σ.tailStart ∣ σ.lab (σ.tailStart - 1) := by
    rw [← Nat.prod_primeFactors_of_squarefree (hsq _ hb)]
    exact Finset.prod_primes_dvd _ (fun r hr => (Nat.prime_of_mem_primeFactors hr).prime)
      fun r hr => hno r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨c, hc⟩ := hdvd
  have hne : σ.lab (σ.tailStart - 1) ≠ σ.lab σ.tailStart := by
    rw [tailStart_spec σ _ le_rfl hm]; exact lab_tailStart_pred_ne σ hpos
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hD0 _ hb1 hc
  have hc1 : c ≠ 1 := by rintro rfl; rw [mul_one] at hc; exact hne hc
  have h2 : 2 * σ.lab σ.tailStart ≤ σ.lab (σ.tailStart - 1) := by
    rw [hc]; have : 2 ≤ c := by omega
    nlinarith
  have := hbin _ hb1 _ hb
  omega

/-- Lemma 13.5, part 2: a prime `r ∣ e_b` with `r ∤ e_{b−1}` is absent from the whole prefix. -/
theorem tail_prime_absent (hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (hD0 : ∀ d ∈ D, d ≠ 0)
    {σ : PathSpec} (hV : σ.Valid h B L D) (hP : σ.Primitive h B L D) {r : ℕ} (hr : r.Prime)
    (hrb : r ∣ σ.lab σ.tailStart) (hrb1 : ¬ r ∣ σ.lab (σ.tailStart - 1)) :
    ∀ k < σ.tailStart, ¬ r ∣ σ.lab k := by
  intro k hk hrk
  have hm : σ.tailStart < σ.m := by have := tailStart_le σ; have := hV.1; omega
  rcases Nat.lt_or_ge k (σ.tailStart - 1) with hk' | hk'
  · exact hrb1 (lab_interval h hDS hD0 hV hP hr hk' (by omega) hm hrk hrb)
  · exact hrb1 (by rw [show σ.tailStart - 1 = k by omega]; exact hrk)

/-- The coefficient of `q` in the displacement of the edges `K`:
`∑_{k∈K, q ∣ e_k} ε_k h e_k/q`. -/
def coefIn (σ : PathSpec) (q : ℕ) (K : Finset ℕ) : ℤ :=
  ∑ k ∈ K.filter (fun k => q ∣ σ.lab k), oaiSgn (σ.sgn k) * (h : ℤ) * ((σ.lab k / q : ℕ) : ℤ)

/-- Lemma 13.5, part 2: the coefficient of a tail-only prime in the suffix displacement is
nonzero modulo `p`. -/
theorem coef_suffix_not_dvd {σ : PathSpec} (hV : σ.Valid h B L D) (hh : 0 < h) (hph : h < σ.p)
    (hpL : L < σ.p) {r : ℕ} (hrb : r ∣ σ.lab σ.tailStart)
    (hrabs : ∀ k < σ.tailStart, ¬ r ∣ σ.lab k) :
    ¬ (σ.p : ℤ) ∣ coefIn h σ r (Finset.Ico σ.i0 σ.m) := by
  have hp : σ.p.Prime := bandSet_prime hV.2.2.2.2.1
  have hm : σ.tailStart < σ.m := by have := tailStart_le σ; have := hV.1; omega
  have hi0 : σ.i0 < σ.m := hV.2.2.2.2.2.2.1
  set b₀ := σ.tailStart
  set e := σ.lab (σ.m - 1)
  set s := σ.sgn (σ.m - 1)
  have hrb' : r ∣ e := by
    have he : σ.lab b₀ = e := tailStart_spec σ b₀ le_rfl hm
    rw [← he]; exact hrb
  have hfil : (Finset.Ico σ.i0 σ.m).filter (fun k => r ∣ σ.lab k) =
      Finset.Ico (max σ.i0 b₀) σ.m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hrk⟩
      by_contra hcon
      have : k < b₀ := by omega
      exact hrabs k this hrk
    · rintro ⟨hk1, hk2⟩
      refine ⟨⟨by omega, hk2⟩, ?_⟩
      rw [tailStart_spec σ k (by omega) hk2]; exact hrb'
  have hcoef : coefIn h σ r (Finset.Ico σ.i0 σ.m) =
      ((σ.m - max σ.i0 b₀ : ℕ) : ℤ) * (oaiSgn s * h * ((e / r : ℕ) : ℤ)) := by
    unfold coefIn
    rw [hfil, Finset.sum_congr rfl fun k hk => by
      have hk' := Finset.mem_Ico.1 hk
      rw [sgn_tail h hV k (by omega) hk'.2, tailStart_spec σ k (by omega) hk'.2]]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hcoef]
  have hpe : ¬ σ.p ∣ e := hV.2.2.2.2.2.1 _ (by omega)
  refine not_dvd_mul3 hp (fun hd => ?_) (fun hd => ?_) (fun hd => hpe ?_) s
  · have := Nat.le_of_dvd (by omega) hd; have := hV.2.1; omega
  · have := Nat.le_of_dvd hh hd; omega
  · exact hd.trans (Nat.div_dvd_of_dvd hrb')

/-- Lemma 13.5, part 3: if `q` occurs before the tail and `r ∣ e_b`, `r ∤ e_{b−1}`, then the
coefficient of `q` in `z_{b−1} − z_0` is nonzero modulo `r`. -/
theorem coef_prefix_not_dvd (hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (hD0 : ∀ d ∈ D, d ≠ 0)
    {σ : PathSpec} (hV : σ.Valid h B L D) (hP : σ.Primitive h B L D) {q r : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hqpre : ∃ k < σ.tailStart, q ∣ σ.lab k) (hrb : r ∣ σ.lab σ.tailStart)
    (hrb1 : ¬ r ∣ σ.lab (σ.tailStart - 1)) :
    ¬ (r : ℤ) ∣ coefIn h σ q (Finset.Ico 0 σ.tailStart) := by
  intro hdvd
  obtain ⟨x, hx⟩ := hP.1
  have hm : σ.tailStart < σ.m := by have := tailStart_le σ; have := hV.1; omega
  set b₀ := σ.tailStart with hb₀
  have hrabs := tail_prime_absent h hDS hD0 hV hP hr hrb hrb1
  set Q := (Finset.range b₀).filter (fun k => q ∣ σ.lab k) with hQ
  have hQne : Q.Nonempty := by
    obtain ⟨k, hk, hqk⟩ := hqpre
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hqk⟩⟩
  set i := Q.min' hQne with hi
  set j := Q.max' hQne with hj
  have hiQ := Finset.mem_filter.1 (Q.min'_mem hQne)
  have hjQ := Finset.mem_filter.1 (Q.max'_mem hQne)
  rw [← hi] at hiQ
  rw [← hj] at hjQ
  have hib : i < b₀ := Finset.mem_range.1 hiQ.1
  have hjb : j < b₀ := Finset.mem_range.1 hjQ.1
  have hij : i ≤ j := Q.min'_le j (Q.max'_mem hQne)
  -- the occurrences of `q` before the tail are exactly `[i, j]`
  have hocc : ∀ k < b₀, q ∣ σ.lab k ↔ i ≤ k ∧ k ≤ j := by
    intro k hk
    constructor
    · intro hqk
      have hkQ : k ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hqk⟩
      exact ⟨Q.min'_le k hkQ, Q.le_max' k hkQ⟩
    · rintro ⟨hk1, hk2⟩
      rcases Nat.eq_or_lt_of_le hk1 with h1 | h1
      · rw [← h1]; exact hiQ.2
      rcases Nat.eq_or_lt_of_le hk2 with h2 | h2
      · rw [h2]; exact hjQ.2
      exact lab_interval h hDS hD0 hV hP hq h1 h2 (by omega) hiQ.2 hjQ.2
  -- the displacement of `[i, j]` is `q` times the coefficient
  have hcoefeq : coefIn h σ q (Finset.Ico 0 b₀) = coefIn h σ q (Finset.Ico i (j + 1)) := by
    unfold coefIn
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨-, hk⟩, hqk⟩
      have := (hocc k hk).1 hqk
      exact ⟨⟨this.1, by omega⟩, hqk⟩
    · rintro ⟨⟨hk1, hk2⟩, hqk⟩
      exact ⟨⟨Nat.zero_le _, by omega⟩, hqk⟩
  have hS : σ.off h (j + 1) - σ.off h i = (q : ℤ) * coefIn h σ q (Finset.Ico i (j + 1)) := by
    rw [off_sub_eq_sum h σ (by omega : i ≤ j + 1)]
    unfold coefIn
    rw [Finset.mul_sum]
    have hfil : (Finset.Ico i (j + 1)).filter (fun k => q ∣ σ.lab k) = Finset.Ico i (j + 1) := by
      refine Finset.filter_true_of_mem fun k hk => ?_
      have hk' := Finset.mem_Ico.1 hk
      exact (hocc k (by omega)).2 ⟨hk'.1, by omega⟩
    rw [hfil]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.1 hk
    have hqk : q ∣ σ.lab k := (hocc k (by omega)).2 ⟨hk'.1, by omega⟩
    have : ((σ.lab k / q : ℕ) : ℤ) * q = σ.lab k := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hqk]
    rw [← this]; ring
  have hrS : (r : ℤ) ∣ σ.off h (j + 1) - σ.off h i := by
    rw [hS, ← hcoefeq]; exact dvd_mul_of_dvd_right hdvd _
  -- the reversed path from `z_{b₀}` down to `z_i` contradicts primitivity
  have hrS' : r ∈ σ.supp := mem_supp_of_dvd_lab h hD0 hV hr hm hrb
  have hab : i < b₀ := hib
  refine hP.2 x hx i b₀ true r (b₀ - j - 1) hab hm.le (by omega) hrS' ?_ ?_
  · refine sub_valid h hV hab hm.le true (mem_bandSet_of_dvd_lab h hDS hD0 hV hr hm hrb)
      (fun t ht => ?_) (by omega) ?_
    · rw [sub_lab]
      simp only [↓reduceIte]
      exact hrabs _ (by omega)
    · rw [sub_off_rev h σ i b₀ r _ (by omega), sub_off_rev h σ i b₀ r _ (by omega),
        show b₀ - (b₀ - i) = i by omega, show b₀ - (b₀ - j - 1) = j + 1 by omega]
      have := dvd_neg.2 hrS
      rw [show -(σ.off h (j + 1) - σ.off h i) =
        σ.off h i - σ.off h b₀ - (σ.off h (j + 1) - σ.off h b₀) by ring] at this
      exact this
  · refine ⟨?_, sub_edge_qual h σ hx hab hm.le true r (b₀ - j - 1)⟩
    rw [sub_p]
    simp only [subStart, ↓reduceIte]
    exact qual_dvd_cur h hx hm hrb

/-- OAI Lemma 13.5, parts 2 and 3 combined: a primitive specification has a nonempty prefix
before its final constant block and a tail prime `r ∈ S` with `r ∣ e_b`, absent from the prefix,
whose suffix coefficient is nonzero modulo `p`, and modulo which every prefix prime has a nonzero
coefficient in `z_{b−1} − z_0`. -/
theorem primitive_tail_prime (hsq : ∀ d ∈ D, Squarefree d)
    (hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (hD0 : ∀ d ∈ D, d ≠ 0)
    (hbin : ∀ d ∈ D, ∀ d' ∈ D, d < 2 * d') {σ : PathSpec} (hV : σ.Valid h B L D)
    (hP : σ.Primitive h B L D) (hh : 0 < h) (hph : h < σ.p) (hpL : L < σ.p) :
    0 < σ.tailStart ∧ ∃ r, r.Prime ∧ r ∈ bandSet B ∧ r ∣ σ.lab σ.tailStart ∧
      (∀ k < σ.tailStart, ¬ r ∣ σ.lab k) ∧
      ¬ (σ.p : ℤ) ∣ coefIn h σ r (Finset.Ico σ.i0 σ.m) ∧
      ∀ q, q.Prime → (∃ k < σ.tailStart, q ∣ σ.lab k) →
        ¬ (r : ℤ) ∣ coefIn h σ q (Finset.Ico 0 σ.tailStart) := by
  have hpos := tailStart_pos h hV hh hph hpL
  obtain ⟨r, hr, hrb, hrb1⟩ := exists_tail_prime h hsq hD0 hbin hV hpos
  have hm : σ.tailStart < σ.m := by have := tailStart_le σ; have := hV.1; omega
  have hrabs := tail_prime_absent h hDS hD0 hV hP hr hrb hrb1
  exact ⟨hpos, r, hr, mem_bandSet_of_dvd_lab h hDS hD0 hV hr hm hrb, hrb, hrabs,
    coef_suffix_not_dvd h hV hh hph hpL hrb hrabs,
    fun q hq hqpre => coef_prefix_not_dvd h hDS hD0 hV hP hq hr hqpre hrb hrb1⟩

end PathSpec

end

end GelfondSarnak.Morphic

