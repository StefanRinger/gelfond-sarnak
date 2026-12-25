import GelfondSarnak.PisotNumeration.CQLocActOne
import GelfondSarnak.PisotNumeration.CSmp4Par

/-!
# Paired quadratic words: one box represented on an interval

Paper, proof of Proposition `c:quadratic-sampling`, as `csmp4_rep_boxJ`: one box represented on
an interval `J` containing it, with the terminal changes counted by `csmp4_termchange_card` and
the frozen-index changes by `cqloc_card_idx_change_le`:

  error `e₀ + 2 #{grid-bad}/Y + W_max (#{terminal changes} + #{index changes})/Y + #(J ∖ box)/Y`.

* `cqloc_rep_insert`, `cqloc_idxchange_card`, `CQuadData.cqloc_rep_boxJ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Inserting points into the interval of a paired local representation. -/
theorem cqloc_rep_insert {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J J' : Finset ℕ} {err : ℝ}
    (h : CQuadLocalRep sh ε N k θ en Y G J err) (hJ : J ⊆ J') (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) :
    CQuadLocalRep sh ε N k θ en Y G J' (err + (J' \ J).card / Y) := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  refine ⟨data, hd, tw, htw, f, hf, term, hterm, ?_⟩
  rw [← Finset.sum_sdiff hJ, mul_add]
  set D := ∑ ι, (data.mass ι : ℂ) * term ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι) (data.datum ι).P
      Prod.fst (clocUpperV (1 : Fld β) ε N) (f ι)
      (fun i j => cqlocLowerValue β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j))))
  have h2 : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ ≤ (J' \ J).card / Y := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc Y⁻¹ * ‖∑ y ∈ J' \ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J' \ J, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => hG y)) (by positivity)
      _ = (J' \ J).card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp
  calc ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y + (Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖
      ≤ ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ + ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖ := by
        rw [add_sub_assoc]; exact norm_add_le _ _
    _ ≤ (J' \ J).card / Y + err := add_le_add h2 hb
    _ = err + (J' \ J).card / Y := add_comm _ _

open Classical in
/-- Paper: c:quadratic-sampling, the sample points of a box near a frozen-index change. -/
theorem cqloc_idxchange_card {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (hb : 0 < β)
    (l wmax : ℕ) (A₀ : ℤ) (L : ℕ) {G : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ))
    (hG : ∀ i j, csmp4V pp i j ((A₀ + ((L + wmax : ℕ) : ℤ) : ℤ) : ℝ) -
      csmp4V pp i j (A₀ : ℝ) ≤ G) :
    (((range L).filter (fun n : ℕ => cqlocIdxChange pp l wmax (A₀ + n))).card : ℝ) ≤
      sh.ng * sh.nS * ((wmax : ℝ) * (4 * G / β ^ l + 1)) := by
  set x : Fin sh.ng → Fin sh.nS → ℕ → ℝ := fun i j n =>
    csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ) with hx
  have hsub : (range L).filter (fun n : ℕ => cqlocIdxChange pp l wmax (A₀ + n)) ⊆
      (range L).filter (fun n : ℕ => ∃ q : Fin sh.ng × Fin sh.nS, ∃ w ≤ wmax,
        cqlocIdx β l (x q.1 q.2 (n + w)) ≠ cqlocIdx β l (x q.1 q.2 n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨i, j, w, hw, hne⟩ := hn.2
    refine ⟨hn.1, (i, j), w, hw, ?_⟩
    simp only [hx]
    have : (((A₀ + (n : ℤ)) + (w : ℤ) : ℤ) : ℝ) = ((A₀ + ((n + w : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [← this]; exact hne
  have h1 := csmp4_card_filter_exists (range L) (fun (n : ℕ) (q : Fin sh.ng × Fin sh.nS) =>
    ∃ w ≤ wmax, cqlocIdx β l (x q.1 q.2 (n + w)) ≠ cqlocIdx β l (x q.1 q.2 n))
  have hβl : 0 < β ^ l := pow_pos hb _
  have hq : ∀ q : Fin sh.ng × Fin sh.nS,
      ((((range L).filter (fun n : ℕ => ∃ w ≤ wmax,
        cqlocIdx β l (x q.1 q.2 (n + w)) ≠ cqlocIdx β l (x q.1 q.2 n))).card : ℕ) : ℝ) ≤
        (wmax : ℝ) * (4 * G / β ^ l + 1) := by
    intro q
    have hc := cqloc_card_idx_change_le hb (x q.1 q.2)
      (fun n n' hnn => hmono q.1 q.2 (A₀ + n) (A₀ + n') (by omega) (by omega))
      l wmax L ((range L).filter (fun n : ℕ => ∃ w ≤ wmax,
        cqlocIdx β l (x q.1 q.2 (n + w)) ≠ cqlocIdx β l (x q.1 q.2 n))) (fun n hn => by
        rw [Finset.mem_filter] at hn
        exact ⟨Finset.mem_range.mp hn.1, hn.2⟩)
    refine hc.trans ?_
    have hG' : x q.1 q.2 (L + wmax) - x q.1 q.2 0 ≤ G := by
      have := hG q.1 q.2
      simp only [hx]
      convert this using 3 <;> push_cast <;> ring
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    gcongr
  calc (((range L).filter (fun n : ℕ => cqlocIdxChange pp l wmax (A₀ + n))).card : ℝ)
      ≤ (((range L).filter (fun n : ℕ => ∃ q : Fin sh.ng × Fin sh.nS, ∃ w ≤ wmax,
        cqlocIdx β l (x q.1 q.2 (n + w)) ≠ cqlocIdx β l (x q.1 q.2 n))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ q : Fin sh.ng × Fin sh.nS, (wmax : ℝ) * (4 * G / β ^ l + 1) := by
        refine (Nat.cast_le.mpr h1).trans ?_
        push_cast
        exact Finset.sum_le_sum fun q _ => by convert hq q
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

namespace CQuadData

variable (q : CQuadData)

open Classical in
/-- Paper: c:quadratic-sampling, one box represented on an interval `J` containing it:
error `e₀ + 2 #{grid-bad}/Y + W_max (#{terminal changes} + #{index changes})/Y + #(J∖box)/Y`. -/
theorem cqloc_rep_boxJ (hcode : CTorCodeStatement q.β) {δsp : ℝ} (hδ : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊q.β⌋₊) → (∀ d ∈ l', d ≤ ⌊q.β⌋₊) →
      hornerR q.β l ≠ hornerR q.β l' → δsp ≤ |hornerR q.β l - hornerR q.β l'|)
    {sh : CSampLocalShape q.β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ} {Y : ℝ}
    (hY : 0 ≤ Y) (hY1 : 0 < Y) (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : PisotLocalHypotheses (1 : Fld q.β) sh ε N
      (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT q.β ε N) pp.Dst (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊)
    (readP : (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (badP : Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊))
    (hreadP : ∀ g ∉ badP, ∀ x ∈ ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding q.β x (2 * csampW q.β ε N), κ.word.drop (csampW q.β ε N) = readP g)
    (readM : ℕ → (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (badM : ℕ → Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊))
    (hreadM : ∀ r g, g ∉ badM r → ∀ v : ℕ,
      ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ ((r + 1) * csampW q.β ε N)))) ∈
        ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g →
      readM r g = cqlocMirWord q.β v r (csampW q.β ε N))
    (Jt : ℕ) (hA1 : 1 ≤ csampA1 q.β) (hA : csampA1 q.β ≤ csampH q.β ε N)
    (hW0 : 0 < csampW q.β ε N)
    (hr₀ : ∃ r₀, csampA1 q.β < r₀ ∧ r₀ ≤ csampH q.β ε N ∧
      r₀ * csampW q.β ε N = csampK q.β ε N + csampW q.β ε N)
    (hHJ : csampH q.β ε N + 1 ≤ Jt) (hJ : Jt ≤ csampH q.β ε N + clocUpperCount sh ε N)
    (htail : (⌊q.β⌋₊ : ℝ) * ((1 / q.β) ^ csampW q.β ε N / (1 - 1 / q.β)) ≤ 1 / 2)
    (hnat : ∀ i j (z : ℤ), A₀ ≤ z → ∃ n : ℕ, csmp4V pp i j (z : ℝ) = n)
    {Gb : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) ∧ csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ))
    (hGb : ∀ i j, csmp4V pp i j ((A₀ + ((L + (⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N) : ℕ) :
        ℤ) : ℤ) : ℝ) - csmp4V pp i j (A₀ : ℝ) ≤ Gb)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cqlocAct sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) ((A₀ + n : ℤ) : ℝ))
    (Jset : Finset ℕ) (hsub : (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat) ⊆ Jset) :
    CQuadLocalRep sh ε N k θ pp.jj Y G Jset
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => cqlocGridBad pp ε N hR badP badM Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N : ℕ) + 1 : ℝ) *
          ((Gb / q.β ^ (Jt * csampW q.β ε N) + 1) / δsp + 1)) +
          sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N : ℕ) : ℝ) *
          (4 * Gb / q.β ^ (Jt * csampW q.β ε N - 1) + 1))) / Y +
        ((Jset \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card : ℝ) / Y) := by
  have h1 := q.cqloc_box_rep (k := k) (θ := θ) hcode hY hY1 pp Q₀ hQ₀ A₀ hA₀ L bad U w hw
    hWmax hPLH htr hR readP badP hreadP readM badM hreadM Jt hA1 hA hW0 hr₀ hHJ hJ htail hnat
    G hG hGact
  have h2 := cqloc_rep_insert h1 hsub hY1 hG
  refine cqloc_rep_mono h2 ?_
  have hmono' : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / (1 : ℝ) ∧
        csmp4V pp i j (z : ℝ) / (1 : ℝ) ≤ csmp4V pp i j (z' : ℝ) / (1 : ℝ) := by
    intro i j z z' hz hzz
    simp only [div_one]
    exact hmono i j z z' hz hzz
  have htc := csmp4_termchange_card q.one_lt hδ hsp pp (1 : ℝ) (Jt * csampW q.β ε N)
    (⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N) A₀ L hmono' (G := Gb)
    (fun i j => by simp only [div_one]; exact hGb i j)
  have hic := cqloc_idxchange_card pp q.beta_pos (Jt * csampW q.β ε N - 1)
    (⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N) A₀ L (G := Gb)
    (fun i j z z' hz hzz => (hmono i j z z' hz hzz).2) hGb
  have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
  have : Wmax * ((((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp 1
      (Jt * csampW q.β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N) (A₀ + n))).card : ℝ) +
      (((Finset.range L).filter (fun n : ℕ => cqlocIdxChange pp (Jt * csampW q.β ε N - 1)
      (⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N) (A₀ + n))).card : ℝ)) / Y ≤
      Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N : ℕ) + 1 : ℝ) *
          ((Gb / q.β ^ (Jt * csampW q.β ε N) + 1) / δsp + 1)) +
          sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N : ℕ) : ℝ) *
          (4 * Gb / q.β ^ (Jt * csampW q.β ε N - 1) + 1))) / Y := by
    apply div_le_div_of_nonneg_right _ hY
    exact mul_le_mul_of_nonneg_left (add_le_add htc hic) hWm
  linarith

end CQuadData

end GelfondSarnak.PisotNumeration
