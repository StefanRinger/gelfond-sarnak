import GelfondSarnak.PisotNumeration.CXFsmAct
import GelfondSarnak.PisotNumeration.CNegTBox

/-!
# The local representation of a case-(B) window system in one box

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), used for window systems in the
proof of Theorem `c:full-automata`: in one box `[A₀, A₀ + L)`, given the tests (an arbitrary test
predicate `Hyp` closed under deleting atoms) for the sampled data and the translation error,
`Y^{-1} ∑_{y ∈ box} G(y)` admits the local representation of case (B) with error
`e₀ + 2 #(grid-bad)/Y + W_max (#(terminal changes) + #(frozen index changes))/Y`, for every
bounded window system of case (B) whose terminal factors only see the digits above `J_t W`
(`cxfsm_box_rep`, the analogue of `cnegS_box_rep`); `cxfsm_rep_boxJ` is the analogue of
`cnegT_rep_boxJ` (an interval containing the box, all errors explicit).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:arithmetic-sampling, case (B), the local representation of a window system in
one box. -/
theorem cxfsm_box_rep (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    {sh : CSampLocalShape β} {Hyp : CSampLocalData sh → Prop}
    (hres : ∀ (data : CSampLocalData sh), Hyp data → ∀ (keep : Fin data.count → Prop)
      [DecidablePred keep], Hyp (csmp4Restrict data keep))
    {ε N : ℝ} {k : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hY1 : 0 < Y) (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : Hyp (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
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
    (Jt Jm : ℕ) (hHm : cnegHm β ε N ≤ Jm) (hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N)
    (hint : ∀ i j (z : ℤ), A₀ ≤ z → ∃ v : ℤ, 0 ≤ v ∧ csmp4V pp i j (z : ℝ) = v)
    (S : CXFcmSys sh) (hS : S.Bounded)
    (hTm : S.TermOK (csmp4V pp) (A₀ : ℝ) (Jt * csampW β ε N))
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cxfcmSAct ε N S Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) Jt Jm ((A₀ + n : ℤ) : ℝ)) :
    CXFsmRepG Hyp ε N k S.Fl Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n))).card : ℝ) / Y +
        Wmax * ((((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp ((1 : Fld β) : ℝ)
          (Jt * csampW β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ) +
          (((Finset.range L).filter (fun n : ℕ => cnegSIdxChange pp Jm (csampW β ε N)
            (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ)) / Y) := by
  have hc1 : ((1 : Fld β) : ℝ) = 1 := by simp
  set wmax := ⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N with hwmax
  set W := csampW β ε N with hWd
  set Gt : ℤ → ℂ := fun z => cxfsmGt ε N S Q₀ (fun i => (pp.mm i : ℝ))
    (csmp4V pp) hR read Jt Jm (z : ℝ) with hGtd
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => cxfsm_Gt_norm ε N S hS Q₀ _ _ hR read Jt Jm _
  set chg : ℤ → Prop := fun y => csmp4TermChange pp ((1 : Fld β) : ℝ) (Jt * W) wmax y ∨
    cnegSIdxChange pp Jm W wmax y with hchg
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ => chg (A₀ + n))).image
      (fun n : ℕ => A₀ + n) with hE
  have hcore := cxfsm_rep_core (k := k) hres S.Fl hY hY1 pp A₀ hA₀ L bad E U w hw
    hWmax hPLH Gt hGt (htr Gt hGt)
    (fun y => cxfsmTermC S (csmp4V pp) (y : ℝ))
    (fun y => cxfsm_termC_norm S hS (csmp4V pp) (y : ℝ))
    (fun y u => csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ) ((pp.Dst * u : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hQ₀)
    (fun y => cxfsmF ε N S (csmp4V pp) hR read Jt Jm (y : ℝ))
    (fun y b j => ⟨cxfsm_F_grid ε N S _ hR read Jt Jm _ b j,
      cxfsm_F_norm ε N S hS _ hR read Jt Jm _ b j⟩) ?_ G hG
  · refine cxfsm_rep_mono hcore ?_
    have h1 : ((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card ≤
        ((Finset.range L).filter
          (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgb
      apply hn.2
      rw [hGact n (Finset.mem_range.mp hn.1)]
      symm
      have hz : A₀ ≤ A₀ + (n : ℤ) := by omega
      choose vz hvz0 hvz using fun i j => hint i j (A₀ + n) hz
      refine cxfsm_Gt_eq_act hP hd hcode ε N S Q₀ _ _ hR read cellBad hread hWdec Jt Jm hHm hJm
        _ vz hvz hvz0 ?_ ?_
      · intro i j kk hkk hin
        apply hgb
        left
        refine ⟨i, j, kk, hkk, ?_⟩
        rw [hc1, div_one, hvz]
        exact hin
      · intro i j kk hkk hin
        apply hgb
        right
        refine ⟨i, j, kk, hkk, ?_⟩
        rw [hvz]
        exact hin
    have h2 : ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => chg (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      obtain ⟨n', hn', he⟩ := Finset.mem_image.mp hn.2
      rw [Finset.mem_filter] at hn'
      have : n' = n := by omega
      rw [← this]
      exact hn'.2
    have h3 : ((Finset.range L).filter (fun n : ℕ => chg (A₀ + n))).card ≤
        ((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp ((1 : Fld β) : ℝ)
          (Jt * W) wmax (A₀ + n))).card +
        ((Finset.range L).filter (fun n : ℕ => cnegSIdxChange pp Jm W wmax (A₀ + n))).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hn.2 with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
    have h1' : (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) ≤ (((Finset.range L).filter
          (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n))).card : ℝ) := by
      exact_mod_cast h1
    have h23 : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp ((1 : Fld β) : ℝ)
          (Jt * W) wmax (A₀ + n))).card : ℝ) +
        (((Finset.range L).filter (fun n : ℕ => cnegSIdxChange pp Jm W wmax (A₀ + n))).card
          : ℝ) := by exact_mod_cast h2.trans h3
    have e1 : 2 * (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) / Y ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n))).card : ℝ) / Y := by
      gcongr
    have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y ≤
        Wmax * ((((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp ((1 : Fld β) : ℝ)
          (Jt * W) wmax (A₀ + n))).card : ℝ) +
        (((Finset.range L).filter (fun n : ℕ => cnegSIdxChange pp Jm W wmax (A₀ + n))).card
          : ℝ)) / Y := by
      gcongr
    linarith
  · -- the factorization on retained translates
    intro y hy hyE u hu1 huU x hx1 hxN t ht1 htT
    obtain ⟨n, hnL, -, rfl⟩ := csmp3Jg_mem hy
    have hnot : ¬ chg (A₀ + n) := by
      intro hc
      exact hyE (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hnL, hc⟩, rfl⟩)
    have hwle : x + pp.Dst * u * t ≤ wmax := by
      have : pp.Dst * u * t ≤ pp.Dst * U * csampT β ε N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ huU) htT
      omega
    have hcast : (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) =
        ((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) + ((pp.Dst * u : ℕ) : ℝ) * (((t : ℕ) : ℤ) : ℝ)) := by
      push_cast; ring
    have hcast2 : (((A₀ + n : ℤ) + ((x + pp.Dst * u * t : ℕ) : ℤ) : ℤ) : ℝ) =
        ((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) + ((pp.Dst * u : ℕ) : ℝ) *
          (((t : ℕ) : ℤ) : ℝ)) := by push_cast; ring
    show cxfsmGt ε N S Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) hR read Jt Jm
        (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) = _
    rw [hcast]
    refine cxfsm_Gt_factor ε N S Q₀ _ _ hR read Jt Jm _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · intro i j
      unfold csmp4V
      rw [csmp2PolyX_eval]
    · rw [csmp4_twist_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      ring
    · intro i j
      rw [← hcast2]
      refine hTm i j (A₀ + n) _ (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (by omega) fun l hl => ?_
      by_contra hne
      apply hnot
      left
      refine ⟨i, j, x + pp.Dst * u * t, hwle, l, hl, ?_⟩
      rw [hc1, div_one, div_one]
      exact hne
    · intro i j
      by_contra hne
      apply hnot
      right
      refine ⟨i, j, x + pp.Dst * u * t, hwle, ?_⟩
      rw [hcast2]
      exact hne

open Classical in
/-- Paper: c:arithmetic-sampling, case (B): one box of a window system represented on an
interval `J` containing it, with the grid-bad error split into positive and negative
coordinates, the terminal changes counted by `csmp4_termchange_card` and the frozen-index
changes by `cnegT_idx_card` (the analogue of `cnegT_rep_boxJ`). -/
theorem cxfsm_rep_boxJ (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    {δsp : ℝ} (hδ : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) →
      hornerR β l ≠ hornerR β l' → δsp ≤ |hornerR β l - hornerR β l'|)
    {sh : CSampLocalShape β} {Hyp : CSampLocalData sh → Prop}
    (hres : ∀ (data : CSampLocalData sh), Hyp data → ∀ (keep : Fin data.count → Prop)
      [DecidablePred keep], Hyp (csmp4Restrict data keep))
    {ε N : ℝ} {k : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hY1 : 0 < Y) (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : Hyp (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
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
    (Jt Jm : ℕ) (hHm : cnegHm β ε N ≤ Jm) (hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N)
    (hint : ∀ i j (z : ℤ), A₀ ≤ z → ∃ v : ℤ, 0 ≤ v ∧ csmp4V pp i j (z : ℝ) = v)
    {Gb Ub : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) ∧ csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ))
    (hGb : ∀ i j, csmp4V pp i j ((A₀ + ((L + (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) : ℕ) :
        ℤ) : ℤ) : ℝ) - csmp4V pp i j (A₀ : ℝ) ≤ Gb)
    (hUb : ∀ m, |cnegUpV β (Jm * csampW β ε N) m| ≤ Ub)
    (S : CXFcmSys sh) (hS : S.Bounded)
    (hTm : S.TermOK (csmp4V pp) (A₀ : ℝ) (Jt * csampW β ε N))
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cxfcmSAct ε N S Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) Jt Jm ((A₀ + n : ℤ) : ℝ))
    (Jset : Finset ℕ) (hsub : (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat) ⊆ Jset) :
    CXFsmRepG Hyp ε N k S.Fl Y G Jset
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
  have h1 := cxfsm_box_rep (k := k) hP hd hcode hres hY hY1 pp Q₀ hQ₀ A₀ hA₀ L bad U w
    hw hWmax hPLH htr hR read cellBad hread hWdec Jt Jm hHm hJm hint S hS hTm G hG hGact
  have h2 := cxfsm_rep_insert h1 hsub hY1 hG
  refine cxfsm_rep_mono h2 ?_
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
