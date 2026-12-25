import GelfondSarnak.PisotNumeration.CSmp4Act
import GelfondSarnak.PisotNumeration.CSmp4Cell

/-!
# Counting the grid-bad points and the terminal changes of a box

* `csmp4_polyR_le`: `R(x) ≤ C_R x^s` for `x ≥ 1`;
* `csmp4V_poly`: `R_ij` as a real polynomial of degree `s` with leading coefficient
  `a_s m_i^s / B_p`;
* `csmp4_gridbad_card`: the grid-bad points of a box, by a union bound over the copies and
  the used upper labels;
* `csmp4_termchange_card`: the sample points of a box near a terminal change.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem csmp4_polyR_le (s : ℕ) (a : ℕ → ℤ) {Bp : ℕ} (hBp : 0 < Bp) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ x : ℝ, 1 ≤ x → |csmp2PolyR s a Bp x| ≤ CR * x ^ s := by
  refine ⟨(∑ l ∈ range (s + 1), |(a l : ℝ)|) / Bp, by positivity, fun x hx => ?_⟩
  have hB : (0 : ℝ) < Bp := by exact_mod_cast hBp
  unfold csmp2PolyR
  rw [abs_div, abs_of_pos hB, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hB,
    Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ x) _)]
  have hl' : l ≤ s := by have := Finset.mem_range.mp hl; omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hl') (abs_nonneg _)

/-- `R_ij` as a real polynomial. -/
theorem csmp4V_poly {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (i : Fin sh.ng)
    (j : Fin sh.nS) :
    (∀ z, (csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) 0).eval z =
      csmp4V pp i j z) ∧
    (csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) 0).natDegree = sh.s ∧
    (csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) 0).coeff sh.s =
      (pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s := by
  obtain ⟨hd, hl⟩ := csmp2PolyX_natDegree sh.s_pos pp.Bp_pos pp.lead_ne (pp.mm_ne i)
    (pp.jj j) (pp.bsh (pp.jj j)) 0
  refine ⟨fun z => ?_, hd, ?_⟩
  · rw [csmp2PolyX_eval]; unfold csmp4V; push_cast; ring_nf
  · rw [← hl, Polynomial.leadingCoeff, hd]

omit [Fact (IsIntegral ℤ β)] in
/-- The union bound for a filter by an existential. -/
theorem csmp4_card_filter_exists {α ι : Type} [Fintype ι] [DecidableEq α] (s : Finset α)
    (p : α → ι → Prop) [∀ a, Decidable (∃ i, p a i)] [∀ a i, Decidable (p a i)] :
    (s.filter (fun a => ∃ i, p a i)).card ≤ ∑ i, (s.filter (fun a => p a i)).card := by
  have : s.filter (fun a => ∃ i, p a i) = Finset.univ.biUnion (fun i => s.filter (fun a => p a i)) := by
    ext a; simp
  rw [this]
  exact Finset.card_biUnion_le

open Classical in
/-- Paper: c:arithmetic-sampling, the grid-bad points of a box. -/
theorem csmp4_gridbad_card {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (c : Fld β)
    (ε N : ℝ) {R : ℕ} (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jt : ℕ) (A₀ : ℤ)
    (L : ℕ) {Bnd : ℝ} (hBnd0 : 0 ≤ Bnd)
    (hb : ∀ i j (k : Fin (clocUpperCount sh ε N)), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      (((range L).filter (fun n : ℕ => csmp4GridIdx R hR (physPoint β
        (-((csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ) / (c : ℝ)) /
          β ^ (clocUpperB (β := β) ε N k)))) ∈ cellBad)).card : ℝ) ≤ Bnd) :
    (((range L).filter (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card
      : ℝ) ≤ sh.ng * sh.nS * clocUpperCount sh ε N * Bnd := by
  have hB0 : ∀ i j (k : Fin (clocUpperCount sh ε N)),
      (((range L).filter (fun n : ℕ => csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧ csmp4GridIdx R hR
        (physPoint β (-((csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ) / (c : ℝ)) /
          β ^ (clocUpperB (β := β) ε N k)))) ∈ cellBad)).card : ℝ) ≤ max Bnd 0 := by
    intro i j k
    by_cases hk : csampH β ε N + 1 + (k : ℕ) ≤ Jt
    · refine le_trans ?_ ((hb i j k hk).trans (le_max_left _ _))
      exact_mod_cast Finset.card_le_card (fun n hn => by
        simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩)
    · have : ((range L).filter (fun n : ℕ => csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧ csmp4GridIdx R hR
          (physPoint β (-((csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ) / (c : ℝ)) /
            β ^ (clocUpperB (β := β) ε N k)))) ∈ cellBad)) = ∅ :=
        Finset.filter_false_of_mem fun n _ h => hk h.1
      rw [this]; simp
  -- the union bound
  have h1 := csmp4_card_filter_exists (range L) (fun (n : ℕ) (q : Fin sh.ng × Fin sh.nS ×
      Fin (clocUpperCount sh ε N)) => csampH β ε N + 1 + (q.2.2 : ℕ) ≤ Jt ∧
      csmp4GridIdx R hR (physPoint β (-((csmp4V pp q.1 q.2.1 ((A₀ + (n : ℤ) : ℤ) : ℝ) /
        (c : ℝ)) / β ^ (clocUpperB (β := β) ε N q.2.2)))) ∈ cellBad)
  have hfil : (range L).filter (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n)) =
      (range L).filter (fun n : ℕ => ∃ q : Fin sh.ng × Fin sh.nS × Fin (clocUpperCount sh ε N),
        csampH β ε N + 1 + (q.2.2 : ℕ) ≤ Jt ∧
        csmp4GridIdx R hR (physPoint β (-((csmp4V pp q.1 q.2.1 ((A₀ + (n : ℤ) : ℤ) : ℝ) /
          (c : ℝ)) / β ^ (clocUpperB (β := β) ε N q.2.2)))) ∈ cellBad) := by
    refine Finset.filter_congr fun n _ => ?_
    unfold csmp4GridBad
    constructor
    · rintro ⟨i, j, k, hk, hin⟩; exact ⟨(i, j, k), hk, hin⟩
    · rintro ⟨⟨i, j, k⟩, hk, hin⟩; exact ⟨i, j, k, hk, hin⟩
  rw [hfil]
  have h2 : (((range L).filter (fun n : ℕ => ∃ q : Fin sh.ng × Fin sh.nS ×
      Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (q.2.2 : ℕ) ≤ Jt ∧
        csmp4GridIdx R hR (physPoint β (-((csmp4V pp q.1 q.2.1 ((A₀ + (n : ℤ) : ℤ) : ℝ) /
          (c : ℝ)) / β ^ (clocUpperB (β := β) ε N q.2.2)))) ∈ cellBad)).card : ℝ) ≤
      ∑ q : Fin sh.ng × Fin sh.nS × Fin (clocUpperCount sh ε N), (max Bnd 0) := by
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    exact Finset.sum_le_sum fun q _ => by convert hB0 q.1 q.2.1 q.2.2; push_cast; ring
  refine h2.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, max_eq_left hBnd0]
  push_cast; ring_nf; exact le_rfl

open Classical in
/-- Paper: c:arithmetic-sampling, the sample points of a box near a terminal change. -/
theorem csmp4_termchange_card (hβ : 1 < β) {δsp : ℝ} (hδ : 0 < δsp) (hsp : ∀ l l' : List ℕ,
    (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) → hornerR β l ≠ hornerR β l' →
      δsp ≤ |hornerR β l - hornerR β l'|)
    {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (c : ℝ) (h wmax : ℕ) (A₀ : ℤ) (L : ℕ)
    {G : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / c ∧ csmp4V pp i j (z : ℝ) / c ≤ csmp4V pp i j (z' : ℝ) / c)
    (hG : ∀ i j, csmp4V pp i j ((A₀ + ((L + wmax : ℕ) : ℤ) : ℤ) : ℝ) / c -
      csmp4V pp i j (A₀ : ℝ) / c ≤ G) :
    (((range L).filter (fun n : ℕ => csmp4TermChange pp c h wmax (A₀ + n))).card : ℝ) ≤
      sh.ng * sh.nS * (((wmax : ℝ) + 1) * ((G / β ^ h + 1) / δsp + 1)) := by
  set x : Fin sh.ng → Fin sh.nS → ℕ → ℝ := fun i j n =>
    csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ) / c with hx
  have hsub : (range L).filter (fun n : ℕ => csmp4TermChange pp c h wmax (A₀ + n)) ⊆
      (range L).filter (fun n : ℕ => ∃ q : Fin sh.ng × Fin sh.nS, ∃ w ≤ wmax, ∃ l, h ≤ l ∧
        digitAt β (x q.1 q.2 (n + w)) l ≠ digitAt β (x q.1 q.2 n) l) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨i, j, w, hw, l, hl, hne⟩ := hn.2
    refine ⟨hn.1, (i, j), w, hw, l, hl, ?_⟩
    simp only [hx]
    have : (((A₀ + (n : ℤ)) + (w : ℤ) : ℤ) : ℝ) = ((A₀ + ((n + w : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [← this]; exact hne
  have h1 := csmp4_card_filter_exists (range L) (fun (n : ℕ) (q : Fin sh.ng × Fin sh.nS) =>
    ∃ w ≤ wmax, ∃ l, h ≤ l ∧ digitAt β (x q.1 q.2 (n + w)) l ≠ digitAt β (x q.1 q.2 n) l)
  have hβh : 0 < β ^ h := pow_pos (by linarith) _
  have hq : ∀ q : Fin sh.ng × Fin sh.nS,
      ((((range L).filter (fun n : ℕ => ∃ w ≤ wmax, ∃ l, h ≤ l ∧
        digitAt β (x q.1 q.2 (n + w)) l ≠ digitAt β (x q.1 q.2 n) l)).card : ℕ) : ℝ) ≤
        ((wmax : ℝ) + 1) * ((G / β ^ h + 1) / δsp + 1) := by
    intro q
    have hc := csmp4_card_change_le hβ hδ hsp (x q.1 q.2)
      (fun n => (hmono q.1 q.2 (A₀ + n) (A₀ + n) (by omega) le_rfl).1)
      (fun n n' hnn => (hmono q.1 q.2 (A₀ + n) (A₀ + n') (by omega) (by omega)).2)
      h wmax L ((range L).filter (fun n : ℕ => ∃ w ≤ wmax, ∃ l, h ≤ l ∧
        digitAt β (x q.1 q.2 (n + w)) l ≠ digitAt β (x q.1 q.2 n) l)) (fun n hn => by
        rw [Finset.mem_filter] at hn
        exact ⟨Finset.mem_range.mp hn.1, hn.2⟩)
    refine hc.trans ?_
    have hG' : x q.1 q.2 (L + wmax) - x q.1 q.2 0 ≤ G := by
      have := hG q.1 q.2
      simp only [hx]
      convert this using 3 <;> push_cast <;> ring
    have hw0 : (0 : ℝ) ≤ (wmax : ℝ) + 1 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hw0
    gcongr
  calc (((range L).filter (fun n : ℕ => csmp4TermChange pp c h wmax (A₀ + n))).card : ℝ)
      ≤ (((range L).filter (fun n : ℕ => ∃ q : Fin sh.ng × Fin sh.nS, ∃ w ≤ wmax, ∃ l, h ≤ l ∧
        digitAt β (x q.1 q.2 (n + w)) l ≠ digitAt β (x q.1 q.2 n) l)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ q : Fin sh.ng × Fin sh.nS, ((wmax : ℝ) + 1) * ((G / β ^ h + 1) / δsp + 1) := by
        refine (Nat.cast_le.mpr h1).trans ?_
        push_cast
        exact Finset.sum_le_sum fun q _ => by convert hq q
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end GelfondSarnak.PisotNumeration
