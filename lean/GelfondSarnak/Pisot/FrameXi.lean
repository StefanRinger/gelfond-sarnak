import GelfondSarnak.Pisot.FrameQuotient
import GelfondSarnak.Pisot.Finiteness

/-!
# The quotient formula (Appendix C, Lemma `c:frame-quotient`)

Modulo `K`, the action of a padded legal word `w` at a minimal image of type `a₀` is
`A₀^{|w|} Ξ(val_β w)`, for one `A₀ ∈ G/K` and one additive map `Ξ : ℤ[β, β⁻¹] → G/K`; the
restriction of `Ξ` to `ℤ[β]` is killed by `D₀ = ord Ξ(1)`.

* `A₀`, the action of a single low zero (`zero_cons`), `g(V₀, 0^l) = A₀^l` (`cls_zeros`);
* the normalized action `A₀^{-l} g(V₀, w)` (`nrm`): conjugation by `A₀` under a low zero
  (`nrm_zero_cons`), invariance under high zero padding (`nrm_append_zeros`), dependence only on
  the value, and the defining relations of `K` for differences (`nrm_diff`);
* `Ξ(z) = A₀^E (n(a) n(b)^{-1}) A₀^{-E}` for any padded legal `a, b` with
  `β^E z = val a − val b`; Lemma `c:simultaneous-finiteness` gives such representations, with a
  common middle word for two increments (additivity).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {q : ℕ} {β : ℝ}

/-! ### Values of low-first words -/

theorem valLF_nil (β : ℝ) : valLF β ([] : List (Fin q)) = 0 := by
  simp [valLF]

theorem valLF_cons (β : ℝ) (a : Fin q) (w : List (Fin q)) :
    valLF β (a :: w) = (a : ℕ) + β * valLF β w := by
  unfold valLF
  show ∑ i : Fin (w.length + 1), _ = _
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ]
    ring

theorem valLF_append (β : ℝ) (w v : List (Fin q)) :
    valLF β (w ++ v) = valLF β w + β ^ w.length * valLF β v := by
  induction w with
  | nil => simp [valLF_nil]
  | cons a w ih =>
    rw [List.cons_append, valLF_cons, valLF_cons, ih, List.length_cons, pow_succ]
    ring

theorem valLF_eq_hornerR (β : ℝ) (w : List (Fin q)) :
    valLF β w = hornerR β (w.map Fin.val).reverse := by
  induction w with
  | nil => simp [valLF_nil, hornerR]
  | cons a w ih =>
    rw [valLF_cons, ih, List.map_cons, List.reverse_cons, hornerR_append]
    ring

/-- The word of zeros. -/
def zeros (hq : 0 < q) (l : ℕ) : List (Fin q) := List.replicate l ⟨0, hq⟩

theorem zeros_length (hq : 0 < q) (l : ℕ) : (zeros hq l).length = l := List.length_replicate

theorem zeros_succ (hq : 0 < q) (l : ℕ) : zeros hq (l + 1) = ⟨0, hq⟩ :: zeros hq l := rfl

theorem zeros_add (hq : 0 < q) (k l : ℕ) : zeros hq (k + l) = zeros hq k ++ zeros hq l := by
  unfold zeros
  rw [List.replicate_add]

theorem valLF_zeros (β : ℝ) (hq : 0 < q) (l : ℕ) : valLF β (zeros hq l) = 0 := by
  rw [valLF_eq_hornerR, zeros, List.map_replicate, List.reverse_replicate]
  exact hornerR_replicate_zero β l

theorem fullLegal_zeros (hβ : 0 < β) (hq : 0 < q) (l : ℕ) : FullLegal β (zeros hq l) := by
  intro c hc
  unfold zeros
  rw [List.map_replicate, List.reverse_replicate]
  exact legalFrom_zeros hβ (caps_mem hc).1 l

theorem legalLF_append_zeros (hβ : 1 < β) (hq : 0 < q) {w : List (Fin q)} (hw : LegalLF β w)
    (k : ℕ) : LegalLF β (w ++ zeros hq k) := by
  unfold LegalLF Legal zeros
  rw [List.map_append, List.reverse_append, List.map_replicate, List.reverse_replicate,
    legalFrom_append]
  refine ⟨legalFrom_zeros (by linarith) one_pos k, ?_⟩
  rw [capAfter_zeros hβ.le zero_le_one le_rfl, mul_one, min_eq_left (one_le_pow₀ hβ.le)]
  exact hw

theorem padded_append_zeros (hq : 0 < q) {w : List (Fin q)} {k : ℕ} (hk : g0 β ≤ k) :
    Padded β (w ++ zeros hq k) :=
  Padded.append_left (padded_replicate_zero hq hk)

theorem legalLF_zeros_append (hβ : 0 < β) (hq : 0 < q) {w : List (Fin q)} (hw : FullLegal β w)
    (k : ℕ) : LegalLF β (zeros hq k ++ w) :=
  ((fullLegal_zeros hβ hq k).append hw).legalLF

/-! ### Legal digit words as low-first words -/

/-- Digits of a word legal from a cap `c ≤ 1` are `< β`. -/
theorem legalFrom_digit_lt (hβ : 0 < β) :
    ∀ (l : List ℕ) (c : ℝ), 0 < c → c ≤ 1 → LegalFrom β c l → ∀ d ∈ l, (d : ℝ) < β
  | [], _, _, _, _, d, hd => absurd hd List.not_mem_nil
  | j :: l, c, hc0, hc1, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · have : β * c ≤ β := by nlinarith
      linarith [h.1]
    · exact legalFrom_digit_lt hβ l _ (capStep_mem h.1).1 (capStep_mem h.1).2 h.2 d hd

/-- The low-first word of a high-first digit list. -/
def toWord (hq : 0 < q) (l : List ℕ) : List (Fin q) :=
  l.reverse.map fun d => (⟨d % q, Nat.mod_lt d hq⟩ : Fin q)

theorem toWord_val (hq : 0 < q) {l : List ℕ} (hl : ∀ d ∈ l, d < q) :
    ((toWord hq l).map Fin.val).reverse = l := by
  unfold toWord
  rw [List.map_map]
  have : List.map (Fin.val ∘ fun d => (⟨d % q, Nat.mod_lt d hq⟩ : Fin q)) l.reverse = l.reverse := by
    conv_rhs => rw [← List.map_id l.reverse]
    refine List.map_congr_left fun d hd => ?_
    exact Nat.mod_eq_of_lt (hl d (List.mem_reverse.1 hd))
  rw [this, List.reverse_reverse]

/-- A finite expansion, scaled by a large power of `β`, is the value of a padded legal
low-first word. -/
theorem FinExp.exists_word (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) {v : ℝ} (hv : FinExp β v) :
    ∃ e : ℕ, ∀ E : ℕ, e ≤ E → ∃ w : List (Fin q), LegalLF β w ∧ Padded β w ∧
      valLF β w = β ^ E * v := by
  have hβ : 1 < β := hP.2.1
  have hq : 0 < q := by omega
  obtain ⟨l, e, hl, rfl⟩ := hv
  refine ⟨e, fun E hE => ?_⟩
  set l' := l ++ List.replicate (E - e) 0 with hl'
  have hcap := capAfter_mem l 1 one_pos le_rfl hl
  have hlegal : Legal β l' := by
    unfold Legal
    rw [hl', legalFrom_append]
    exact ⟨hl, legalFrom_zeros (by linarith) hcap.1 _⟩
  have hdig : ∀ d ∈ l', d < q := by
    intro d hd
    have h1 := legalFrom_digit_lt (by linarith) l' 1 one_pos le_rfl hlegal d hd
    have h2 : d ≤ ⌊β⌋₊ := Nat.le_floor h1.le
    omega
  refine ⟨toWord hq l' ++ zeros hq (g0 β), ?_, padded_append_zeros hq le_rfl, ?_⟩
  · refine legalLF_append_zeros hβ hq ?_ _
    unfold LegalLF
    rw [toWord_val hq hdig]
    exact hlegal
  · rw [valLF_append, valLF_zeros, mul_zero, add_zero, valLF_eq_hornerR, toWord_val hq hdig,
      hl', hornerR_append', hornerR_replicate_zero, add_zero, List.length_replicate]
    have hpe : β ^ E = β ^ (E - e) * β ^ e := by rw [← pow_add, Nat.sub_add_cancel hE]
    have hpos : β ^ e ≠ 0 := pow_ne_zero _ (by linarith)
    rw [hpe]
    field_simp

/-- A representation of `z` by padded legal words: `β^E z = val a − val b`. -/
def XiRep (β z : ℝ) (E : ℕ) (a b : List (Fin q)) : Prop :=
  LegalLF β a ∧ Padded β a ∧ LegalLF β b ∧ Padded β b ∧ β ^ E * z = valLF β a - valLF β b

/-- Lemma `c:simultaneous-finiteness` gives representations of two increments with a common
middle word. -/
theorem exists_rep3 (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) {x y : ℝ}
    (hx : x ∈ ZInv β) (hy : y ∈ ZInv β) :
    ∃ (E : ℕ) (a b c : List (Fin q)), XiRep β x E a b ∧ XiRep β y E b c ∧
      XiRep β (x + y) E a c := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, |x| + |y| ≤ M := ⟨⌈|x| + |y|⌉₊, Nat.le_ceil _⟩
  have hMz : (M : ℝ) ∈ ZInv β := Subalgebra.natCast_mem _ M
  have hxa := neg_abs_le x
  have hya := neg_abs_le y
  have hxb := le_abs_self x
  have hyb := le_abs_self y
  obtain ⟨t, -, -, -, hfin⟩ := simultaneousFiniteness_of hW hP
    [(M : ℝ), M + y, M + y + x] (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨hMz, Nat.cast_nonneg M⟩
      · exact ⟨Subalgebra.add_mem _ hMz hy, by linarith⟩
      · exact ⟨Subalgebra.add_mem _ (Subalgebra.add_mem _ hMz hy) hx, by linarith⟩) 1 one_pos
  obtain ⟨e1, h1⟩ := (hfin (M : ℝ) (by simp)).exists_word hP hqβ
  obtain ⟨e2, h2⟩ := (hfin (M + y) (by simp)).exists_word hP hqβ
  obtain ⟨e3, h3⟩ := (hfin (M + y + x) (by simp)).exists_word hP hqβ
  obtain ⟨c, hc, hcp, hcv⟩ := h1 (e1 + e2 + e3) (by omega)
  obtain ⟨b, hb, hbp, hbv⟩ := h2 (e1 + e2 + e3) (by omega)
  obtain ⟨a, ha, hap, hav⟩ := h3 (e1 + e2 + e3) (by omega)
  refine ⟨e1 + e2 + e3, a, b, c, ⟨ha, hap, hb, hbp, ?_⟩, ⟨hb, hbp, hc, hcp, ?_⟩,
    ⟨ha, hap, hc, hcp, ?_⟩⟩
  · rw [hav, hbv]; ring
  · rw [hbv, hcv]; ring
  · rw [hav, hcv]; ring

variable {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

/-! ### The action of a single zero -/

/-- Modulo `K`, the action of a padded legal word does not depend on the minimal image. -/
theorem cls_V0 (hP : IsPisot β) (hq : 0 < q) {U : Finset Q} (hU : MinImage N β U)
    {w : List (Fin q)} (hw : LegalLF β w) (hpw : Padded β w) : F.cls U w = F.cls F.V0 w :=
  F.cls_congr hP hq hU F.V0_minImage hw hpw hw hpw rfl rfl

theorem cls_append_padded (hP : IsPisot β) (hq : 0 < q) {U : Finset Q} (hU : MinImage N β U)
    {w v : List (Fin q)} (hw : LegalLF β w) (hpw : Padded β w) (hv : LegalLF β v)
    (hpv : Padded β v) : F.cls U (w ++ v) = F.cls F.V0 v * F.cls F.V0 w := by
  have hwf := fullLegal_of_padded hP hw hpw
  rw [F.cls_append hU hwf (fullLegal_of_padded hP hv hpv),
    F.cls_V0 hP hq (minImage_image hU hwf).1 hv hpv, F.cls_V0 hP hq hU hw hpw]

/-- `A₀`, the action of a single zero modulo `K`. -/
def A0 (hq : 0 < q) : F.FQ :=
  F.cls F.V0 (zeros hq (g0 β + 1)) * (F.cls F.V0 (zeros hq (g0 β)))⁻¹

theorem legalLF_zeros_append' (hP : IsPisot β) (hq : 0 < q) {w : List (Fin q)}
    (hw : LegalLF β w) (hpw : Padded β w) (k : ℕ) : LegalLF β (zeros hq k ++ w) :=
  legalLF_zeros_append (by linarith [hP.2.1]) hq (fullLegal_of_padded hP hw hpw) k

/-- A low zero multiplies the action on the right by `A₀`. -/
theorem cls_zero_cons (hP : IsPisot β) (hq : 0 < q) {w : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) : F.cls F.V0 (⟨0, hq⟩ :: w) = F.cls F.V0 w * F.A0 hq := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have hZl : LegalLF β (zeros hq (g0 β)) := (fullLegal_zeros hβ hq _).legalLF
  have hZp : Padded β (zeros hq (g0 β)) := padded_replicate_zero hq le_rfl
  have hZ1l : LegalLF β (zeros hq (g0 β + 1)) := (fullLegal_zeros hβ hq _).legalLF
  have hZ1p : Padded β (zeros hq (g0 β + 1)) := padded_replicate_zero hq (Nat.le_succ _)
  have h0l : LegalLF β (⟨0, hq⟩ :: w) := legalLF_zeros_append' hP hq hw hpw 1
  have h0p : Padded β (⟨0, hq⟩ :: w) := Padded.append_left (w := zeros hq 1) hpw
  have e : zeros hq (g0 β + 1) ++ w = zeros hq (g0 β) ++ (⟨0, hq⟩ :: w) := by
    rw [zeros_add, List.append_assoc]
    rfl
  have h1 := F.cls_append_padded hP hq F.V0_minImage hZ1l hZ1p hw hpw
  have h2 := F.cls_append_padded hP hq F.V0_minImage hZl hZp h0l h0p
  rw [e, h2] at h1
  rw [A0, ← mul_assoc, ← h1, mul_inv_cancel_right]

theorem cls_zeros_add (hP : IsPisot β) (hq : 0 < q) (n : ℕ) :
    F.cls F.V0 (zeros hq (g0 β + n)) = F.cls F.V0 (zeros hq (g0 β)) * F.A0 hq ^ n := by
  have hβ : 0 < β := by linarith [hP.2.1]
  induction n with
  | zero => rw [add_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [← add_assoc, zeros_succ, F.cls_zero_cons hP hq (fullLegal_zeros hβ hq _).legalLF
      (padded_replicate_zero hq (Nat.le_add_right _ _)), ih, pow_succ, mul_assoc]

/-- `g(V₀, 0^l) = A₀^l` modulo `K` for `l ≥ g₀`. -/
theorem cls_zeros (hP : IsPisot β) (hq : 0 < q) {l : ℕ} (hl : g0 β ≤ l) :
    F.cls F.V0 (zeros hq l) = F.A0 hq ^ l := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have hZl : LegalLF β (zeros hq (g0 β)) := (fullLegal_zeros hβ hq _).legalLF
  have hZp : Padded β (zeros hq (g0 β)) := padded_replicate_zero hq le_rfl
  have hsq := F.cls_append_padded hP hq F.V0_minImage hZl hZp hZl hZp
  rw [← zeros_add, F.cls_zeros_add hP hq (g0 β)] at hsq
  have hg : F.cls F.V0 (zeros hq (g0 β)) = F.A0 hq ^ g0 β := (mul_left_cancel hsq).symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [F.cls_zeros_add hP hq n, hg, pow_add]

/-! ### The normalized action -/

/-- The normalized action `A₀^{−|w|} g(V₀, w)` modulo `K`. -/
def nrm (hq : 0 < q) (w : List (Fin q)) : F.FQ := (F.A0 hq ^ w.length)⁻¹ * F.cls F.V0 w

theorem nrm_zero_cons (hP : IsPisot β) (hq : 0 < q) {w : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) : F.nrm hq (⟨0, hq⟩ :: w) = (F.A0 hq)⁻¹ * F.nrm hq w * F.A0 hq := by
  unfold nrm
  rw [F.cls_zero_cons hP hq hw hpw, List.length_cons, pow_succ, mul_inv_rev]
  simp only [mul_assoc]

theorem nrm_zeros_append (hP : IsPisot β) (hq : 0 < q) {w : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) (k : ℕ) :
    F.nrm hq (zeros hq k ++ w) = (F.A0 hq ^ k)⁻¹ * F.nrm hq w * F.A0 hq ^ k := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    rw [zeros_succ, List.cons_append, F.nrm_zero_cons hP hq (legalLF_zeros_append' hP hq hw hpw k)
      (Padded.append_left hpw), ih, pow_succ]
    group

theorem nrm_append_zeros (hP : IsPisot β) (hq : 0 < q) {w : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) {k : ℕ} (hk : g0 β ≤ k) : F.nrm hq (w ++ zeros hq k) = F.nrm hq w := by
  have hβ : 0 < β := by linarith [hP.2.1]
  unfold nrm
  rw [F.cls_append_padded hP hq F.V0_minImage hw hpw (fullLegal_zeros hβ hq k).legalLF
    (padded_replicate_zero hq hk), F.cls_zeros hP hq hk, List.length_append, zeros_length,
    add_comm, pow_add, mul_inv_rev]
  group

/-- Padding to a common length. -/
theorem exists_pad (hP : IsPisot β) (hq : 0 < q) {w : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) {L : ℕ} (hL : w.length + g0 β ≤ L) :
    ∃ W : List (Fin q), LegalLF β W ∧ Padded β W ∧ W.length = L ∧ valLF β W = valLF β w ∧
      F.nrm hq W = F.nrm hq w := by
  refine ⟨w ++ zeros hq (L - w.length), legalLF_append_zeros hP.2.1 hq hw _,
    padded_append_zeros hq (by omega), by rw [List.length_append, zeros_length]; omega, ?_,
    F.nrm_append_zeros hP hq hw hpw (by omega)⟩
  rw [valLF_append, valLF_zeros, mul_zero, add_zero]

/-- The defining relations of `K` for normalized actions: `n(a) n(b)^{-1}` depends only on
`val a − val b`. -/
theorem nrm_diff (hP : IsPisot β) (hq : 0 < q) {a b a' b' : List (Fin q)} (ha : LegalLF β a)
    (hpa : Padded β a) (hb : LegalLF β b) (hpb : Padded β b) (ha' : LegalLF β a')
    (hpa' : Padded β a') (hb' : LegalLF β b') (hpb' : Padded β b')
    (hv : valLF β a - valLF β b = valLF β a' - valLF β b') :
    F.nrm hq a * (F.nrm hq b)⁻¹ = F.nrm hq a' * (F.nrm hq b')⁻¹ := by
  set L := a.length + b.length + a'.length + b'.length + g0 β
  obtain ⟨A, hA, hpA, hlA, hvA, hnA⟩ := F.exists_pad hP hq ha hpa (L := L) (by omega)
  obtain ⟨B, hB, hpB, hlB, hvB, hnB⟩ := F.exists_pad hP hq hb hpb (L := L) (by omega)
  obtain ⟨A', hA', hpA', hlA', hvA', hnA'⟩ := F.exists_pad hP hq ha' hpa' (L := L) (by omega)
  obtain ⟨B', hB', hpB', hlB', hvB', hnB'⟩ := F.exists_pad hP hq hb' hpb' (L := L) (by omega)
  have h := F.cls_diff hP ⟨F.V0_minImage, hA, hB, hpA, hpB, hlA.trans hlB.symm⟩
    ⟨F.V0_minImage, hA', hB', hpA', hpB', hlA'.trans hlB'.symm⟩ (hlA.trans hlA'.symm)
    (by rw [hvA, hvB, hvA', hvB', hv])
  rw [← hnA, ← hnB, ← hnA', ← hnB']
  unfold nrm
  rw [hlA, hlB, hlA', hlB']
  have e : ∀ x y : F.FQ, (F.A0 hq ^ L)⁻¹ * x * ((F.A0 hq ^ L)⁻¹ * y)⁻¹ =
      (F.A0 hq ^ L)⁻¹ * (x * y⁻¹) * F.A0 hq ^ L := by intro x y; group
  rw [e, e, h]

/-! ### The map `Ξ` -/

open Classical in
/-- `Ξ(z) = A₀^E n(a) n(b)^{-1} A₀^{-E}` for any representation `β^E z = val a − val b`. -/
def xi (hq : 0 < q) (z : ℝ) : F.FQ :=
  if h : ∃ (E : ℕ) (a b : List (Fin q)), XiRep β z E a b then
    F.A0 hq ^ h.choose * (F.nrm hq h.choose_spec.choose *
      (F.nrm hq h.choose_spec.choose_spec.choose)⁻¹) * (F.A0 hq ^ h.choose)⁻¹
  else 1

theorem rep_indep (hP : IsPisot β) (hq : 0 < q) {z : ℝ} {E E' : ℕ} {a b a' b' : List (Fin q)}
    (h : XiRep β z E a b) (h' : XiRep β z E' a' b') :
    F.A0 hq ^ E * (F.nrm hq a * (F.nrm hq b)⁻¹) * (F.A0 hq ^ E)⁻¹ =
      F.A0 hq ^ E' * (F.nrm hq a' * (F.nrm hq b')⁻¹) * (F.A0 hq ^ E')⁻¹ := by
  obtain ⟨ha, hpa, hb, hpb, hv⟩ := h
  obtain ⟨ha', hpa', hb', hpb', hv'⟩ := h'
  have hd := F.nrm_diff hP hq (legalLF_zeros_append' hP hq ha hpa E') (Padded.append_left hpa)
    (legalLF_zeros_append' hP hq hb hpb E') (Padded.append_left hpb)
    (legalLF_zeros_append' hP hq ha' hpa' E) (Padded.append_left hpa')
    (legalLF_zeros_append' hP hq hb' hpb' E) (Padded.append_left hpb') (by
      simp only [valLF_append, valLF_zeros, zeros_length, zero_add]
      rw [← mul_sub, ← mul_sub, ← hv, ← hv']
      ring)
  rw [F.nrm_zeros_append hP hq ha hpa, F.nrm_zeros_append hP hq hb hpb,
    F.nrm_zeros_append hP hq ha' hpa', F.nrm_zeros_append hP hq hb' hpb'] at hd
  set A := F.A0 hq
  have hd' : F.nrm hq a * (F.nrm hq b)⁻¹ =
      A ^ E' * (A ^ E)⁻¹ * (F.nrm hq a' * (F.nrm hq b')⁻¹) * A ^ E * (A ^ E')⁻¹ := by
    have e1 : (A ^ E')⁻¹ * F.nrm hq a * A ^ E' * ((A ^ E')⁻¹ * F.nrm hq b * A ^ E')⁻¹ =
        (A ^ E')⁻¹ * (F.nrm hq a * (F.nrm hq b)⁻¹) * A ^ E' := by group
    have e2 : (A ^ E)⁻¹ * F.nrm hq a' * A ^ E * ((A ^ E)⁻¹ * F.nrm hq b' * A ^ E)⁻¹ =
        (A ^ E)⁻¹ * (F.nrm hq a' * (F.nrm hq b')⁻¹) * A ^ E := by group
    rw [e1, e2] at hd
    calc F.nrm hq a * (F.nrm hq b)⁻¹ =
        A ^ E' * ((A ^ E')⁻¹ * (F.nrm hq a * (F.nrm hq b)⁻¹) * A ^ E') * (A ^ E')⁻¹ := by group
      _ = _ := by rw [hd]; group
  rw [hd']
  group

theorem xi_rep (hP : IsPisot β) (hq : 0 < q) {z : ℝ} {E : ℕ} {a b : List (Fin q)}
    (h : XiRep β z E a b) :
    F.xi hq z = F.A0 hq ^ E * (F.nrm hq a * (F.nrm hq b)⁻¹) * (F.A0 hq ^ E)⁻¹ := by
  have hex : ∃ (E : ℕ) (a b : List (Fin q)), XiRep β z E a b := ⟨E, a, b, h⟩
  unfold xi
  split_ifs
  exact F.rep_indep hP hq hex.choose_spec.choose_spec.choose_spec h

theorem exists_rep (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) {x : ℝ}
    (hx : x ∈ ZInv β) : ∃ (E : ℕ) (a b : List (Fin q)), XiRep β x E a b := by
  obtain ⟨E, a, b, -, h, -, -⟩ := exists_rep3 (q := q) hW hP hqβ hx (Subalgebra.zero_mem _)
  exact ⟨E, a, b, h⟩

/-- `Ξ` is additive on `ℤ[β, β⁻¹]`. -/
theorem xi_add (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) (hq : 0 < q) {x y : ℝ}
    (hx : x ∈ ZInv β) (hy : y ∈ ZInv β) : F.xi hq (x + y) = F.xi hq x * F.xi hq y := by
  obtain ⟨E, a, b, c, h1, h2, h3⟩ := exists_rep3 hW hP hqβ hx hy
  rw [F.xi_rep hP hq h3, F.xi_rep hP hq h1, F.xi_rep hP hq h2]
  group

theorem xi_zero (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) (hq : 0 < q) :
    F.xi hq 0 = 1 := by
  have h := F.xi_add hW hP hqβ hq (Subalgebra.zero_mem (ZInv β)) (Subalgebra.zero_mem (ZInv β))
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- `Ξ(βx) = A₀^{-1} Ξ(x) A₀`. -/
theorem xi_mul_beta (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) (hq : 0 < q)
    {x : ℝ} (hx : x ∈ ZInv β) : F.xi hq (β * x) = (F.A0 hq)⁻¹ * F.xi hq x * F.A0 hq := by
  obtain ⟨E, a, b, h⟩ := exists_rep (q := q) hW hP hqβ hx
  obtain ⟨ha, hpa, hb, hpb, hv⟩ := h
  have h' : XiRep β (β * x) E (⟨0, hq⟩ :: a) (⟨0, hq⟩ :: b) := by
    refine ⟨legalLF_zeros_append' hP hq ha hpa 1, Padded.append_left (w := zeros hq 1) hpa,
      legalLF_zeros_append' hP hq hb hpb 1, Padded.append_left (w := zeros hq 1) hpb, ?_⟩
    rw [valLF_cons, valLF_cons]
    simp only [Nat.cast_zero, zero_add]
    rw [← mul_sub, ← hv]
    ring
  rw [F.xi_rep hP hq h', F.xi_rep hP hq ⟨ha, hpa, hb, hpb, hv⟩, F.nrm_zero_cons hP hq ha hpa,
    F.nrm_zero_cons hP hq hb hpb]
  group

theorem nrm_zeros (hP : IsPisot β) (hq : 0 < q) : F.nrm hq (zeros hq (g0 β)) = 1 := by
  unfold nrm
  rw [zeros_length, F.cls_zeros hP hq le_rfl, inv_mul_cancel]

/-- On values of padded legal words, `Ξ` is the normalized action. -/
theorem xi_valLF (hP : IsPisot β) (hq : 0 < q) {w : List (Fin q)} (hw : LegalLF β w)
    (hpw : Padded β w) : F.xi hq (valLF β w) = F.nrm hq w := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have h : XiRep β (valLF β w) 0 w (zeros hq (g0 β)) :=
    ⟨hw, hpw, (fullLegal_zeros hβ hq _).legalLF, padded_replicate_zero hq le_rfl,
      by rw [pow_zero, one_mul, valLF_zeros, sub_zero]⟩
  rw [F.xi_rep hP hq h, F.nrm_zeros hP hq]
  group

/-- The quotient formula `g(U, w) ≡ A₀^{|w|} Ξ(val_β w) (mod K)`. -/
theorem cls_eq_A0_xi (hP : IsPisot β) (hq : 0 < q) {U : Finset Q} (hU : MinImage N β U)
    {w : List (Fin q)} (hw : LegalLF β w) (hpw : Padded β w) :
    F.cls U w = F.A0 hq ^ w.length * F.xi hq (valLF β w) := by
  rw [F.xi_valLF hP hq hw hpw, nrm, mul_inv_cancel_left, F.cls_V0 hP hq hU hw hpw]

theorem xi_zsmul (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) (hq : 0 < q)
    {x : ℝ} (hx : x ∈ ZInv β) (m : ℤ) : F.xi hq ((m : ℝ) * x) = F.xi hq x ^ m := by
  have hmem : ∀ i : ℤ, (i : ℝ) * x ∈ ZInv β := fun i =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ i) hx
  induction m using Int.induction_on with
  | zero => rw [Int.cast_zero, zero_mul, zpow_zero, F.xi_zero hW hP hqβ hq]
  | succ i ih =>
    have e : (((i : ℤ) + 1 : ℤ) : ℝ) * x = ((i : ℤ) : ℝ) * x + x := by push_cast; ring
    rw [e, F.xi_add hW hP hqβ hq (hmem i) hx, ih, zpow_add_one]
  | pred i ih =>
    have e : ((-(i : ℤ) - 1 : ℤ) : ℝ) * x = ((-(i : ℤ) : ℤ) : ℝ) * x + -x := by push_cast; ring
    have hneg : F.xi hq (-x) = (F.xi hq x)⁻¹ := by
      have h := F.xi_add hW hP hqβ hq hx (Subalgebra.neg_mem _ hx)
      rw [add_neg_cancel, F.xi_zero hW hP hqβ hq] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    rw [e, F.xi_add hW hP hqβ hq (hmem _) (Subalgebra.neg_mem _ hx), ih, hneg, zpow_sub_one]

/-- `D₀ = ord Ξ(1)` kills `Ξ` on `ℤ[β]`: the restriction of `Ξ` to `ℤ[β]` factors through
`ℤ[β]/D₀ℤ[β]`. -/
theorem xi_order (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) (hq : 0 < q)
    {x : ℝ} (hx : x ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    F.xi hq ((orderOf (F.xi hq 1) : ℝ) * x) = 1 := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hβz : β ∈ ZInv β := mem_zinv_self hP.1 hβ0
  set D := orderOf (F.xi hq 1)
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
  obtain ⟨p, rfl⟩ := hx
  suffices h : Polynomial.aeval β p ∈ ZInv β ∧
      F.xi hq ((D : ℝ) * Polynomial.aeval β p) = 1 from h.2
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, algebraMap_int_eq, eq_intCast]
    refine ⟨Subalgebra.intCast_mem _ a, ?_⟩
    have e : (D : ℝ) * (a : ℝ) = (((D : ℤ) * a : ℤ) : ℝ) * 1 := by push_cast; ring
    rw [e, F.xi_zsmul hW hP hqβ hq (Subalgebra.one_mem _), zpow_mul, zpow_natCast,
      pow_orderOf_eq_one, one_zpow]
  | add p r hp hr =>
    rw [map_add]
    refine ⟨Subalgebra.add_mem _ hp.1 hr.1, ?_⟩
    have hmem : ∀ u ∈ ZInv β, (D : ℝ) * u ∈ ZInv β := fun u hu =>
      Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ D) hu
    rw [mul_add, F.xi_add hW hP hqβ hq (hmem _ hp.1) (hmem _ hr.1), hp.2, hr.2, mul_one]
  | monomial n a ih =>
    have e : Polynomial.aeval β (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        β * Polynomial.aeval β (Polynomial.C a * Polynomial.X ^ n) := by
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow, pow_succ]
      ring
    rw [e]
    refine ⟨Subalgebra.mul_mem _ hβz ih.1, ?_⟩
    have e2 : (D : ℝ) * (β * Polynomial.aeval β (Polynomial.C a * Polynomial.X ^ n)) =
        β * ((D : ℝ) * Polynomial.aeval β (Polynomial.C a * Polynomial.X ^ n)) := by ring
    rw [e2, F.xi_mul_beta hW hP hqβ hq (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ D) ih.1),
      ih.2, mul_one, inv_mul_cancel]

/-- Paper, Appendix C, Lemma `c:frame-quotient` (the quotient formula): there are `A₀ ∈ G/K` and
an additive map `Ξ : ℤ[β, β⁻¹] → G/K` (written multiplicatively in its target) with
`g(U, w) ≡ A₀^{|w|} Ξ(val_β w) (mod K)` for every padded legal word and every minimal input image
of type `a₀`; with `D₀ = ord Ξ(1)`, the restriction of `Ξ` to `ℤ[β]` factors through
`ℤ[β]/D₀ℤ[β]`. Also `Ξ(βx) = A₀^{-1} Ξ(x) A₀`. Uses weak finiteness. -/
theorem frameQuotient (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) :
    ∃ (A₀ : F.FQ) (Ξ : ℝ → F.FQ),
      (∀ x ∈ ZInv β, ∀ y ∈ ZInv β, Ξ (x + y) = Ξ x * Ξ y) ∧
      (∀ x ∈ ZInv β, Ξ (β * x) = A₀⁻¹ * Ξ x * A₀) ∧
      (∀ U : Finset Q, MinImage N β U → ∀ w : List (Fin q), LegalLF β w → Padded β w →
        F.cls U w = A₀ ^ w.length * Ξ (valLF β w)) ∧
      (∀ x ∈ Algebra.adjoin ℤ ({β} : Set ℝ), Ξ ((orderOf (Ξ 1) : ℝ) * x) = 1) := by
  have hq : 0 < q := by omega
  exact ⟨F.A0 hq, F.xi hq, fun x hx y hy => F.xi_add hW hP hqβ hq hx hy,
    fun x hx => F.xi_mul_beta hW hP hqβ hq hx,
    fun U hU w hw hpw => F.cls_eq_A0_xi hP hq hU hw hpw,
    fun x hx => F.xi_order hW hP hqβ hq hx⟩

end PisotFrame

end

end GelfondSarnak.Pisot
