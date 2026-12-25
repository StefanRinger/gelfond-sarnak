import GelfondSarnak.Pisot.DigitTableHeads
import Mathlib.GroupTheory.OrderOfElement

/-!
# Lemma `c:cap-reset` and the existence of frames (Appendix C, Section `c:frames`)

* Caps lie in `(0, 1]`, legal words concatenate (`legalFrom_append`), and reading a legal word
  from a reachable cap gives a reachable cap (`capAfter_mem_caps`).
* Lemma `c:cap-reset`: for a Pisot number `β` the reachable caps are elements of `ℤ[β]` with
  bounded conjugates (`capRep_of_legal`), hence finitely many (`caps_finite`); so a fixed word
  `0^{g₀}` takes every reachable cap to `1` (`g0_spec`, `capAfter_zeros`).
* Frames (`c:frames`): "Fix a minimal image `V₀ = Q·z` of type `a₀`, with `z` a return word of full
  type acting identically on `V₀`". A legal word of minimal image size, padded by `0^{g₀}`, has
  full type; it permutes its image, and a power of it acts identically there
  (`exists_pisotFrame`). Hence `PisotFrameExists` holds (`pisotFrameExists_holds`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

/-! ### Caps -/

theorem capAfter_nil (β c : ℝ) : capAfter β c [] = c := rfl

theorem capAfter_cons (β c : ℝ) (j : ℕ) (u : List ℕ) :
    capAfter β c (j :: u) = capAfter β (capStep β c j) u := rfl

theorem capAfter_append (β c : ℝ) (u v : List ℕ) :
    capAfter β c (u ++ v) = capAfter β (capAfter β c u) v := by
  simp [capAfter, List.foldl_append]

theorem legalFrom_append (β c : ℝ) (u v : List ℕ) :
    LegalFrom β c (u ++ v) ↔ LegalFrom β c u ∧ LegalFrom β (capAfter β c u) v := by
  induction u generalizing c with
  | nil => simp [LegalFrom, capAfter_nil]
  | cons j u ih =>
    simp only [List.cons_append, LegalFrom]
    rw [ih, capAfter_cons, and_assoc]

theorem capStep_mem {β c : ℝ} {j : ℕ} (hj : (j : ℝ) < β * c) :
    0 < capStep β c j ∧ capStep β c j ≤ 1 :=
  ⟨lt_min one_pos (by linarith), min_le_left _ _⟩

theorem capAfter_mem {β : ℝ} : ∀ (w : List ℕ) (c : ℝ), 0 < c → c ≤ 1 → LegalFrom β c w →
    0 < capAfter β c w ∧ capAfter β c w ≤ 1
  | [], _, h0, h1, _ => ⟨h0, h1⟩
  | j :: w, c, _, _, h => by
      rw [capAfter_cons]
      exact capAfter_mem w _ (capStep_mem h.1).1 (capStep_mem h.1).2 h.2

theorem one_mem_caps (β : ℝ) : (1 : ℝ) ∈ caps β := ⟨[], trivial, rfl⟩

/-- Reachable caps lie in `(0, 1]`. -/
theorem caps_mem {β c : ℝ} (hc : c ∈ caps β) : 0 < c ∧ c ≤ 1 := by
  obtain ⟨w, hw, rfl⟩ := hc
  exact capAfter_mem w 1 one_pos le_rfl hw

/-- Reading a legal word from a reachable cap gives a reachable cap. -/
theorem capAfter_mem_caps {β c : ℝ} (hc : c ∈ caps β) {u : List ℕ} (hu : LegalFrom β c u) :
    capAfter β c u ∈ caps β := by
  obtain ⟨w, hw, rfl⟩ := hc
  exact ⟨w ++ u, (legalFrom_append β 1 w u).2 ⟨hw, hu⟩, capAfter_append β 1 w u⟩

theorem legalFrom_zeros {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (g : ℕ) :
    LegalFrom β c (List.replicate g 0) := by
  induction g generalizing c with
  | zero => trivial
  | succ g ih =>
    rw [List.replicate_succ]
    have h0 : ((0 : ℕ) : ℝ) < β * c := by simpa using mul_pos hβ hc
    exact ⟨h0, ih (capStep_mem h0).1⟩

/-- Reading `0^g` from a cap `c ∈ [0, 1]` gives the cap `min(1, β^g c)`. -/
theorem capAfter_zeros {β c : ℝ} (hβ : 1 ≤ β) (hc : 0 ≤ c) (hc1 : c ≤ 1) (g : ℕ) :
    capAfter β c (List.replicate g 0) = min 1 (β ^ g * c) := by
  induction g generalizing c with
  | zero => simp [capAfter_nil, hc1]
  | succ g ih =>
    rw [List.replicate_succ, capAfter_cons]
    have h0 : capStep β c 0 = min 1 (β * c) := by simp [capStep]
    rw [h0, ih (le_min zero_le_one (mul_nonneg (by linarith) hc)) (min_le_left _ _)]
    have hg : 1 ≤ β ^ g := one_le_pow₀ hβ
    rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ β ^ g), mul_one, ← mul_assoc,
      ← pow_succ, ← min_assoc, min_eq_left hg]

/-! ### Lemma `c:cap-reset` -/

section CapReset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The bound `(1 + ⌊β⌋)/(1 − |ψ(β)|)` for the conjugates of a cap. -/
def capBound (ψ : Emb β) : ℝ := (1 + ⌊β⌋₊) * (1 - ‖ψ (gen β)‖)⁻¹

/-- A cap represented by an algebraic integer of `ℚ(β)` with bounded conjugates. -/
def CapRep (β : ℝ) [Fact (IsIntegral ℤ β)] (c : ℝ) : Prop :=
  ∃ y : Fld β, IsIntegral ℤ y ∧ (y : ℝ) = c ∧ ∀ ψ : Emb β, ψ ≠ realEmb β → ‖ψ y‖ ≤ capBound ψ

omit [Fact (IsIntegral ℤ β)] in
theorem one_le_capBound (hP : IsPisot β) {ψ : Emb β} (hψ : ψ ≠ realEmb β) : 1 ≤ capBound ψ := by
  have hγ := norm_emb_gen_lt_one hP ψ hψ
  have h1 : 0 < 1 - ‖ψ (gen β)‖ := by linarith
  have h2 : 1 ≤ (1 - ‖ψ (gen β)‖)⁻¹ :=
    (one_le_inv₀ h1).2 (by linarith [norm_nonneg (ψ (gen β))])
  have h3 : (1 : ℝ) ≤ 1 + ⌊β⌋₊ := by linarith [Nat.cast_nonneg (α := ℝ) ⌊β⌋₊]
  exact one_le_mul_of_one_le_of_one_le h3 h2

theorem capRep_one (hP : IsPisot β) : CapRep β 1 :=
  ⟨1, isIntegral_one, by simp, fun ψ hψ => by simpa using one_le_capBound hP hψ⟩

theorem capRep_step (hP : IsPisot β) {c : ℝ} (hc : CapRep β c) (hc1 : c ≤ 1) {j : ℕ}
    (hj : (j : ℝ) < β * c) : CapRep β (capStep β c j) := by
  by_cases h : 1 ≤ β * c - j
  · rw [capStep, min_eq_left h]
    exact capRep_one hP
  · rw [capStep, min_eq_right (le_of_lt (not_le.mp h))]
    obtain ⟨y, hyI, hyc, hyψ⟩ := hc
    refine ⟨gen β * y - (j : Fld β), (isIntegral_gen.mul hyI).sub (isIntegral_natCast j),
      by push_cast [coe_gen, hyc]; ring, fun ψ hψ => ?_⟩
    have hβ0 : 0 < β := by linarith [hP.2.1]
    have hjβ : (j : ℝ) ≤ β := by
      have : β * c ≤ β := by nlinarith
      linarith
    have hjF : (j : ℝ) ≤ ⌊β⌋₊ := by exact_mod_cast Nat.le_floor hjβ
    have hγ := norm_emb_gen_lt_one hP ψ hψ
    have h1 : 0 < 1 - ‖ψ (gen β)‖ := by linarith
    have hB : (1 - ‖ψ (gen β)‖) * capBound ψ = 1 + ⌊β⌋₊ := by
      unfold capBound; field_simp
    rw [map_sub, map_mul, map_natCast]
    calc ‖ψ (gen β) * ψ y - (j : ℂ)‖ ≤ ‖ψ (gen β)‖ * capBound ψ + ⌊β⌋₊ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_natCast]
          exact add_le_add (mul_le_mul_of_nonneg_left (hyψ ψ hψ) (norm_nonneg _)) hjF
      _ ≤ capBound ψ := by linarith only [hB]

theorem capRep_of_legal (hP : IsPisot β) :
    ∀ (w : List ℕ) (c : ℝ), CapRep β c → 0 < c → c ≤ 1 → LegalFrom β c w →
      CapRep β (capAfter β c w)
  | [], _, hc, _, _, _ => hc
  | j :: w, c, hc, _, hc1, h => by
      rw [capAfter_cons]
      exact capRep_of_legal hP w _ (capRep_step hP hc hc1 h.1) (capStep_mem h.1).1
        (capStep_mem h.1).2 h.2

/-- Paper, Appendix C, Lemma `c:cap-reset` (first part): for a Pisot number the reachable caps
form a finite set. -/
theorem caps_finite (hP : IsPisot β) : (caps β).Finite := by
  classical
  set R : ℝ := 1 + ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), capBound ψ
  have hnn : ∀ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), 0 ≤ capBound ψ :=
    fun ψ hψ => le_trans zero_le_one (one_le_capBound hP (Finset.ne_of_mem_erase hψ))
  have hR1 : 1 ≤ R := by linarith [Finset.sum_nonneg hnn]
  refine ((finite_integral_bounded (β := β) R).image (fun x : Fld β => (x : ℝ))).subset ?_
  intro c hc
  obtain ⟨w, hw, rfl⟩ := hc
  obtain ⟨y, hyI, hyc, hyψ⟩ := capRep_of_legal hP w 1 (capRep_one hP) one_pos le_rfl hw
  have hm := capAfter_mem w 1 one_pos le_rfl hw
  refine ⟨y, ⟨hyI, fun ψ => ?_⟩, hyc⟩
  by_cases hψ : ψ = realEmb β
  · subst hψ
    rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs, hyc, abs_of_pos hm.1]
    linarith [hm.2]
  · have hmem : ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β) :=
      Finset.mem_erase.2 ⟨hψ, Finset.mem_univ _⟩
    have := Finset.single_le_sum hnn hmem
    linarith [hyψ ψ hψ]

end CapReset

/-- Paper, Appendix C, Lemma `c:cap-reset`: for a Pisot number `β`, `β^{g₀} c ≥ 1` for every
reachable cap `c`; hence the word `0^{g₀}` takes every reachable cap to `1`. -/
theorem g0_spec {β : ℝ} (hP : IsPisot β) : ∀ c ∈ caps β, 1 ≤ β ^ g0 β * c := by
  classical
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hfin := caps_finite hP
  obtain ⟨m, hm, hmin⟩ := hfin.toFinset.exists_min_image id
    ⟨1, (Set.Finite.mem_toFinset hfin).2 (one_mem_caps β)⟩
  have hm' : m ∈ caps β := (Set.Finite.mem_toFinset hfin).1 hm
  have hm0 := (caps_mem hm').1
  obtain ⟨g, hg⟩ := pow_unbounded_of_one_lt (1 / m) hP.2.1
  have hne : {g : ℕ | ∀ c ∈ caps β, 1 ≤ β ^ g * c}.Nonempty := by
    refine ⟨g, fun c hc => ?_⟩
    have hmc : m ≤ c := hmin c ((Set.Finite.mem_toFinset hfin).2 hc)
    have h1 : 1 < β ^ g * m := (div_lt_iff₀ hm0).1 hg
    have h2 : β ^ g * m ≤ β ^ g * c :=
      mul_le_mul_of_nonneg_left hmc (pow_nonneg (by linarith [hP.2.1]) g)
    linarith
  exact Nat.sInf_mem hne

/-! ### Frames -/

section Frame

variable {q : ℕ}

/-- A low-first word whose reversal can be read from every reachable cap. -/
def FullLegal (β : ℝ) (w : List (Fin q)) : Prop :=
  ∀ c ∈ caps β, LegalFrom β c (w.map Fin.val).reverse

theorem FullLegal.endsFull {β : ℝ} {w : List (Fin q)} (h : FullLegal β w) : EndsFull β w :=
  Set.ext fun c => ⟨fun hc => hc.1, fun hc => ⟨hc, h c hc⟩⟩

theorem FullLegal.legalLF {β : ℝ} {w : List (Fin q)} (h : FullLegal β w) : LegalLF β w :=
  h 1 (one_mem_caps β)

theorem FullLegal.append {β : ℝ} {u v : List (Fin q)} (hu : FullLegal β u)
    (hv : FullLegal β v) : FullLegal β (u ++ v) := by
  intro c hc
  rw [List.map_append, List.reverse_append, legalFrom_append]
  exact ⟨hv c hc, hu _ (capAfter_mem_caps hc (hv c hc))⟩

theorem fullLegal_nil (β : ℝ) : FullLegal β ([] : List (Fin q)) := fun _ _ => trivial

/-- A legal low-first word padded by `0^{g₀}` at the top has full type. -/
theorem fullLegal_pad {β : ℝ} (hβ : 1 < β) (hg : ∀ c ∈ caps β, 1 ≤ β ^ g0 β * c)
    {w : List (Fin q)} (hw : LegalLF β w) (hq : 0 < q) :
    FullLegal β (w ++ List.replicate (g0 β) ⟨0, hq⟩) := by
  intro c hc
  have hrev : ((w ++ List.replicate (g0 β) (⟨0, hq⟩ : Fin q)).map Fin.val).reverse =
      List.replicate (g0 β) 0 ++ (w.map Fin.val).reverse := by
    simp [List.map_replicate, List.reverse_replicate]
  rw [hrev, legalFrom_append]
  obtain ⟨h0, h1⟩ := caps_mem hc
  refine ⟨legalFrom_zeros (by linarith) h0 _, ?_⟩
  rw [capAfter_zeros hβ.le h0.le h1, min_eq_left (hg c hc)]
  exact hw

/-- The `m`-fold repetition of a word. -/
def rep (y : List (Fin q)) (m : ℕ) : List (Fin q) := (List.replicate m y).flatten

theorem rep_zero (y : List (Fin q)) : rep y 0 = [] := rfl

theorem rep_succ (y : List (Fin q)) (m : ℕ) : rep y (m + 1) = y ++ rep y m := by
  simp [rep, List.replicate_succ, List.flatten_cons]

theorem FullLegal.rep {β : ℝ} {y : List (Fin q)} (h : FullLegal β y) (m : ℕ) :
    FullLegal β (Pisot.rep y m) := by
  induction m with
  | zero => rw [rep_zero]; exact fullLegal_nil β
  | succ m ih => rw [rep_succ]; exact h.append ih

theorem run_rep {Q : Type} (N : Automaton q Q) (y : List (Fin q)) (m : ℕ) (s : Q) :
    N.run (rep y m) s = (N.run y)^[m] s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [rep_succ, N.run_append, ih, Function.iterate_succ_apply]

theorem Padded.append_left {β : ℝ} {w z : List (Fin q)} (hz : Padded β z) : Padded β (w ++ z) := by
  obtain ⟨hlen, hzero⟩ := hz
  refine ⟨by simp; omega, fun d hd => hzero d ?_⟩
  rw [List.drop_append, List.length_append] at hd
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append] at hd
  have : w.length + z.length - g0 β - w.length = z.length - g0 β := by omega
  rwa [this] at hd

theorem padded_replicate_zero {β : ℝ} (hq : 0 < q) {l : ℕ} (hl : g0 β ≤ l) :
    Padded β (List.replicate l (⟨0, hq⟩ : Fin q)) := by
  refine ⟨by simpa using hl, fun d hd => ?_⟩
  have := List.mem_of_mem_drop hd
  rw [List.mem_replicate] at this
  rw [this.2]

theorem Padded.rep {β : ℝ} {y : List (Fin q)} (h : Padded β y) : ∀ m, Padded β (Pisot.rep y (m + 1))
  | 0 => by rw [rep_succ, rep_zero, List.append_nil]; exact h
  | m + 1 => by rw [rep_succ]; exact Padded.append_left (Padded.rep h m)

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Paper, Appendix C, `c:frames`: for every automaton on a finite state set and every base
`β > 1` for which `0^{g₀}` resets all caps (Lemma `c:cap-reset`), frame data exist: a legal
return word `z` of full type with minimal image `V₀ = Q·z`, acting identically on `V₀`. -/
theorem exists_pisotFrame (N : Automaton q Q) (β : ℝ) (hβ : 1 < β)
    (hg : ∀ c ∈ caps β, 1 ≤ β ^ g0 β * c) (hq : 0 < q) : Nonempty (PisotFrame N β) := by
  classical
  have hP : ∃ n : ℕ, ∃ w : List (Fin q), LegalLF β w ∧ (N.image Finset.univ w).card = n :=
    ⟨_, [], trivial, rfl⟩
  obtain ⟨w₀, hw₀, hcard⟩ := Nat.find_spec hP
  have hmin : ∀ w : List (Fin q), LegalLF β w → Nat.find hP ≤ (N.image Finset.univ w).card :=
    fun w hw => Nat.find_min' hP ⟨w, hw, rfl⟩
  obtain ⟨y, hyeq⟩ : ∃ y, y = w₀ ++ List.replicate (g0 β) (⟨0, hq⟩ : Fin q) := ⟨_, rfl⟩
  have hy : FullLegal β y := hyeq ▸ fullLegal_pad hβ hg hw₀ hq
  obtain ⟨V, hV⟩ : ∃ V, V = N.image Finset.univ y := ⟨_, rfl⟩
  have hVcard : V.card = Nat.find hP := by
    refine le_antisymm ?_ (hV ▸ hmin y hy.legalLF)
    rw [hV, hyeq, N.image_append]
    exact (N.image_card_le _ _).trans hcard.le
  have hmaps : ∀ s, N.run y s ∈ V := fun s => hV ▸ N.run_mem_image y (Finset.mem_univ s)
  have hinj : Set.InjOn (N.run y) (V : Set Q) := by
    refine Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le ?_)
    have h2 := hmin (y ++ y) (hy.append hy).legalLF
    rw [N.image_append, ← hV] at h2
    rw [hVcard]
    exact h2
  have hiter : ∀ k, ∀ x ∈ V, (N.run y)^[k] x ∈ V := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hmaps _
  let f : V → V := fun x => ⟨N.run y x, hmaps x⟩
  have hfinj : Function.Injective f := fun a b hab =>
    Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
  let σ : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hσk : ∀ k (x : V), (((⇑σ)^[k] x : V) : Q) = (N.run y)^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
      rfl
  obtain ⟨m, hm⟩ : ∃ m, m = Fintype.card (Equiv.Perm V) := ⟨_, rfl⟩
  have hσm : σ ^ m = 1 := by rw [hm]; exact pow_card_eq_one
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rw [hm]; exact Fintype.card_ne_zero)
  have himz : N.image Finset.univ (rep y (m' + 1)) = V := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨s, -, rfl⟩ := N.mem_image_iff.1 ht
      rw [run_rep, Function.iterate_succ_apply]
      exact hiter m' _ (hmaps s)
    · rw [hVcard]
      exact hmin _ (hy.rep _).legalLF
  have hfix : ∀ s ∈ N.image Finset.univ (rep y (m' + 1)), N.run (rep y (m' + 1)) s = s := by
    intro s hs
    rw [himz] at hs
    rw [run_rep, ← hσk (m' + 1) ⟨s, hs⟩, ← Equiv.Perm.coe_pow, hσm]
    rfl
  exact ⟨{ z := rep y (m' + 1)
           legal := (hy.rep _).legalLF
           endsFull := (hy.rep _).endsFull
           minimal := ⟨⟨_, (hy.rep _).legalLF, (hy.rep _).endsFull, rfl⟩,
             fun w hw => by rw [himz, hVcard]; exact hmin w hw⟩
           fixes := hfix
           padded := (hyeq ▸ Padded.append_left (padded_replicate_zero hq le_rfl) :
             Padded β y).rep m' }⟩

end Frame

/-- Paper, Appendix C, `c:frames` with Lemma `c:cap-reset`: `PisotFrameExists` holds. -/
theorem pisotFrameExists_holds : PisotFrameExists := by
  intro β hP _ S _ _ M
  exact exists_pisotFrame (lowFirst M) β hP.2.1 (g0_spec hP) (Nat.succ_pos _)

end

end GelfondSarnak.Pisot
