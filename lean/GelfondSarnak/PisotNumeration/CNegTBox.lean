import GelfondSarnak.PisotNumeration.CNegSEmpty
import GelfondSarnak.PisotNumeration.CNegSIdx
import GelfondSarnak.PisotNumeration.CSmp4Par

/-!
# Case (B) sampling: one box represented on an interval

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): the analogue of
`csmp4_rep_boxJ`. The representation of `cnegS_box_rep` on a box `[A₀, A₀ + L)` is moved to an
interval `J` containing the box; the terminal changes are counted by `csmp4_termchange_card`
and the changes of the frozen index of the deep reading by `cnegS_card_idx_change`.

* `cnegT_gridbad_split`: the grid-bad points split into positive and negative ones;
* `cnegT_neg_gridbad_card`: the union bound for the negative grid-bad points;
* `cnegT_idx_card`: the number of points at which some translate changes a frozen index;
* `cnegT_rep_boxJ`: the representation with all errors made explicit.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Some used negative upper coordinate of some copy lies in a bad grid cell. -/
def cnegTNegBad {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ) {R : ℕ}
    (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jm : ℕ) (y : ℤ) : Prop :=
  ∃ i j, ∃ k : Fin (cnegUpperCount sh ε N), cnegHm β ε N + (k : ℕ) ≤ Jm ∧
    csmp4GridIdx R hR (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N)
      (csmp4V pp i j (y : ℝ))) ∈ cellBad

open Classical in
theorem cnegT_gridbad_split {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ) {R : ℕ}
    (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jt Jm : ℕ) (A₀ : ℤ) (L : ℕ) :
    (((range L).filter (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n))).card : ℝ)
      ≤ (((range L).filter (fun n : ℕ =>
          csmp4GridBad pp (1 : Fld β) ε N hR cellBad Jt (A₀ + n))).card : ℝ) +
        (((range L).filter (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm (A₀ + n))).card
          : ℝ) := by
  have h : (range L).filter (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n)) ⊆
      (range L).filter (fun n : ℕ => csmp4GridBad pp (1 : Fld β) ε N hR cellBad Jt (A₀ + n)) ∪
        (range L).filter (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm (A₀ + n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hn.2 with h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, h⟩
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

open Classical in
/-- Paper: c:arithmetic-sampling, case (B): the union bound for the negative grid-bad points
of a box. -/
theorem cnegT_neg_gridbad_card {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ) {R : ℕ}
    (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jm : ℕ) (A₀ : ℤ) (L : ℕ) {Bnd : ℝ}
    (hBnd0 : 0 ≤ Bnd)
    (hb : ∀ i j (k : Fin (cnegUpperCount sh ε N)), cnegHm β ε N + (k : ℕ) ≤ Jm →
      (((range L).filter (fun n : ℕ => csmp4GridIdx R hR
        (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N)
          (csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤ Bnd) :
    (((range L).filter (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm (A₀ + n))).card : ℝ) ≤
      sh.ng * sh.nS * cnegUpperCount sh ε N * Bnd := by
  set W := csampW β ε N
  set Hm := cnegHm β ε N
  set P : ℕ → Fin sh.ng × Fin sh.nS × Fin (cnegUpperCount sh ε N) → Prop := fun n q =>
    Hm + (q.2.2 : ℕ) ≤ Jm ∧ csmp4GridIdx R hR (cnegPt β ((Hm + q.2.2 - 1) * W)
      (csmp4V pp q.1 q.2.1 ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad with hP
  have hB0 : ∀ q : Fin sh.ng × Fin sh.nS × Fin (cnegUpperCount sh ε N),
      ((((range L).filter (fun n : ℕ => P n q)).card : ℕ) : ℝ) ≤ Bnd := by
    intro q
    by_cases hk : Hm + (q.2.2 : ℕ) ≤ Jm
    · refine le_trans ?_ (hb q.1 q.2.1 q.2.2 hk)
      exact_mod_cast Finset.card_le_card (fun n hn => by
        simp only [Finset.mem_filter, hP] at hn ⊢; exact ⟨hn.1, hn.2.2⟩)
    · have : (range L).filter (fun n : ℕ => P n q) = ∅ :=
        Finset.filter_false_of_mem fun n _ h => hk h.1
      rw [this]; simpa using hBnd0
  have h1 := csmp4_card_filter_exists (range L) P
  have hfil : (range L).filter (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm (A₀ + n)) =
      (range L).filter (fun n : ℕ => ∃ q, P n q) := by
    refine Finset.filter_congr fun n _ => ?_
    unfold cnegTNegBad
    constructor
    · rintro ⟨i, j, k, hk, hin⟩; exact ⟨(i, j, k), hk, hin⟩
    · rintro ⟨⟨i, j, k⟩, hk, hin⟩; exact ⟨i, j, k, hk, hin⟩
  rw [hfil]
  have h2 : (((range L).filter (fun n : ℕ => ∃ q, P n q)).card : ℝ) ≤
      ∑ q : Fin sh.ng × Fin sh.nS × Fin (cnegUpperCount sh ε N), Bnd := by
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    exact Finset.sum_le_sum fun q _ => hB0 q
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

open Classical in
/-- Paper: c:arithmetic-sampling, case (B): the points of a box at which some translate of
size at most `w_max` changes the frozen index of some copy. -/
theorem cnegT_idx_card {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (Jm W wmax : ℕ) (A₀ : ℤ)
    (L : ℕ) {Gb Ub : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' → csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ))
    (hGb : ∀ i j, csmp4V pp i j ((A₀ + ((L + wmax : ℕ) : ℤ) : ℤ) : ℝ) -
      csmp4V pp i j (A₀ : ℝ) ≤ Gb)
    (hUb : ∀ m, |cnegUpV β (Jm * W) m| ≤ Ub) :
    (((range L).filter (fun n : ℕ => cnegSIdxChange pp Jm W wmax (A₀ + n))).card : ℝ) ≤
      sh.ng * sh.nS * (wmax * (dimP β * (Ub * Gb + 1))) := by
  have hUb0 : 0 ≤ Ub := (abs_nonneg _).trans (hUb (calgIdx0 β))
  set x : Fin sh.ng → Fin sh.nS → ℕ → ℝ := fun i j n =>
    csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ) with hx
  have hxm : ∀ i j, Monotone (x i j) := fun i j n n' hnn =>
    hmono i j _ _ (by omega) (by have : (n : ℤ) ≤ n' := by exact_mod_cast hnn
                                 omega)
  set P : ℕ → Fin sh.ng × Fin sh.nS → Prop := fun n q => ∃ w ≤ wmax,
    (fun m => ⌊x q.1 q.2 (n + w) * cnegUpV β (Jm * W) m⌋) ≠
      (fun m => ⌊x q.1 q.2 n * cnegUpV β (Jm * W) m⌋) with hP
  have hsub : (range L).filter (fun n : ℕ => cnegSIdxChange pp Jm W wmax (A₀ + n)) ⊆
      (range L).filter (fun n : ℕ => ∃ q, P n q) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨i, j, w, hw, hne⟩ := hn.2
    refine ⟨hn.1, (i, j), w, hw, ?_⟩
    simp only [hx]
    have e : (((A₀ + (n : ℤ)) + (w : ℤ) : ℤ) : ℝ) = ((A₀ + ((n + w : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    intro h
    apply hne
    unfold cnegSIdx
    rw [e]
    exact h
  have h1 := csmp4_card_filter_exists (range L) P
  have hq : ∀ q : Fin sh.ng × Fin sh.nS,
      ((((range L).filter (fun n : ℕ => P n q)).card : ℕ) : ℝ) ≤
        wmax * (dimP β * (Ub * Gb + 1)) := by
    intro q
    have hc := cnegS_card_idx_change (x q.1 q.2) (hxm q.1 q.2) (cnegUpV β (Jm * W)) wmax L
      ((range L).filter (fun n : ℕ => P n q)) (fun n hn => by
        rw [Finset.mem_filter] at hn
        exact ⟨Finset.mem_range.mp hn.1, hn.2⟩)
    refine hc.trans ?_
    have hG' : x q.1 q.2 (L + wmax) - x q.1 q.2 0 ≤ Gb := by
      have := hGb q.1 q.2
      simp only [hx]
      convert this using 3 <;> push_cast <;> ring
    have hd0 : 0 ≤ x q.1 q.2 (L + wmax) - x q.1 q.2 0 := by
      have := hxm q.1 q.2 (Nat.zero_le (L + wmax)); linarith
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∑ m, (|cnegUpV β (Jm * W) m| * (x q.1 q.2 (L + wmax) - x q.1 q.2 0) + 1)
        ≤ ∑ _m : Fin (dimP β), (Ub * Gb + 1) := Finset.sum_le_sum fun m _ => by
          have := mul_le_mul (hUb m) hG' hd0 hUb0
          linarith
      _ = dimP β * (Ub * Gb + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (((range L).filter (fun n : ℕ => cnegSIdxChange pp Jm W wmax (A₀ + n))).card : ℝ)
      ≤ (((range L).filter (fun n : ℕ => ∃ q, P n q)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ q : Fin sh.ng × Fin sh.nS, (wmax : ℝ) * (dimP β * (Ub * Gb + 1)) := by
        refine (Nat.cast_le.mpr h1).trans ?_
        push_cast
        exact Finset.sum_le_sum fun q _ => hq q
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

open Classical in
/-- Paper: c:arithmetic-sampling, case (B): one box represented on an interval `J`
containing it, with the grid-bad error split into positive and negative coordinates, the
terminal changes counted by `csmp4_termchange_card` and the frozen-index changes by
`cnegT_idx_card`. -/
theorem cnegT_rep_boxJ (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    {δsp : ℝ} (hδ : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) →
      hornerR β l ≠ hornerR β l' → δsp ≤ |hornerR β l - hornerR β l'|)
    (lam : ℝ → ℤ) {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ} {Y : ℝ} (hY : 0 ≤ Y)
    (hY1 : 0 < Y) (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : CNegLocalHyp sh ε N (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g)
    (hWdec : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N)
    (Jt Jm : ℕ) (hA : csampA1 β ≤ csampH β ε N) (hAm : csampA1 β ≤ cnegHm β ε N)
    (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJ : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hHm : cnegHm β ε N ≤ Jm) (hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N)
    (hint : ∀ i j (z : ℤ), A₀ ≤ z → ∃ v : ℤ, 0 ≤ v ∧ csmp4V pp i j (z : ℝ) = v)
    (hent : ∀ i j (z : ℤ), A₀ ≤ z →
      Jm * csampW β ε N ≤ ccharEntryIndex β (csmp4V pp i j (z : ℝ)))
    {Gb Ub : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) ∧ csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ))
    (hGb : ∀ i j, csmp4V pp i j ((A₀ + ((L + (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) : ℕ) :
        ℤ) : ℤ) : ℝ) - csmp4V pp i j (A₀ : ℝ) ≤ Gb)
    (hUb : ∀ m, |cnegUpV β (Jm * csampW β ε N) m| ≤ Ub)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cnegSAct lam sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) ((A₀ + n : ℤ) : ℝ))
    (Jset : Finset ℕ) (hsub : (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat) ⊆ Jset) :
    CNegLocalRep sh ε N k θ pp.jj Y G Jset
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp (1 : Fld β) ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y +
        2 * (((Finset.range L).filter
          (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm (A₀ + n))).card : ℝ) / Y +
        Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N : ℕ) + 1 : ℝ) *
          ((Gb / β ^ (Jt * csampW β ε N) + 1) / δsp + 1))) / Y +
        Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N : ℕ) : ℝ) *
          (dimP β * (Ub * Gb + 1)))) / Y +
        ((Jset \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card : ℝ) / Y) := by
  have hβ : 1 < β := hP.2.1
  have hc1 : ((1 : Fld β) : ℝ) = 1 := by simp
  set wmax := ⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N with hwmax
  have h1 := cnegS_box_rep (k := k) (θ := θ) hP hd hcode lam hY hY1 pp Q₀ hQ₀ A₀ hA₀ L bad U w
    hw hWmax hPLH htr hR read cellBad hread hWdec Jt Jm hA hAm hW0 hr₀ hHJ hJ hHm hJm hint hent
    G hG hGact
  have h2 := cnegS_rep_insert h1 hsub hY1 hG
  refine cnegS_rep_mono h2 ?_
  have hmono' : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / ((1 : Fld β) : ℝ) ∧
        csmp4V pp i j (z : ℝ) / ((1 : Fld β) : ℝ) ≤ csmp4V pp i j (z' : ℝ) / ((1 : Fld β) : ℝ) :=
    fun i j z z' hz hzz => by rw [hc1, div_one, div_one]; exact hmono i j z z' hz hzz
  have htc := csmp4_termchange_card hβ hδ hsp pp ((1 : Fld β) : ℝ) (Jt * csampW β ε N)
    wmax A₀ L (G := Gb) hmono' (fun i j => by rw [hc1, div_one, div_one]; exact hGb i j)
  have hidx := cnegT_idx_card pp Jm (csampW β ε N) wmax A₀ L
    (fun i j z z' hz hzz => (hmono i j z z' hz hzz).2) hGb hUb
  have hsplit := cnegT_gridbad_split pp ε N hR cellBad Jt Jm A₀ L
  have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
  have e1 : 2 * (((Finset.range L).filter
      (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n))).card : ℝ) / Y ≤
      2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp (1 : Fld β) ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y +
        2 * (((Finset.range L).filter
          (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm (A₀ + n))).card : ℝ) / Y := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hY
    linarith
  have e2 : Wmax * ((((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp ((1 : Fld β) : ℝ)
          (Jt * csampW β ε N) wmax (A₀ + n))).card : ℝ) +
          (((Finset.range L).filter (fun n : ℕ => cnegSIdxChange pp Jm (csampW β ε N)
            wmax (A₀ + n))).card : ℝ)) / Y ≤
      Wmax * (sh.ng * sh.nS * (((wmax : ℕ) + 1 : ℝ) *
          ((Gb / β ^ (Jt * csampW β ε N) + 1) / δsp + 1))) / Y +
        Wmax * (sh.ng * sh.nS * ((wmax : ℕ) * (dimP β * (Ub * Gb + 1)))) / Y := by
    rw [← add_div, ← mul_add]
    apply div_le_div_of_nonneg_right _ hY
    exact mul_le_mul_of_nonneg_left (add_le_add htc hidx) hWm
  linarith

end GelfondSarnak.PisotNumeration
