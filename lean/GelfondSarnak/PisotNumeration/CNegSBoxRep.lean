import GelfondSarnak.PisotNumeration.CNegSAct

/-!
# Case (B) sampling: the local representation in one box

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): the analogue of `csmp4_box_rep`.
Given the tests of case (B) for the sampled data (`CNegLocalHyp`) and the translation error,
`Y^{-1} ∑_{y ∈ box} G(y)` admits the local representation of case (B) with error
`e₀ + 2 #(grid-bad)/Y + W_max (#(terminal changes) + #(frozen index changes))/Y`, provided the
arguments of the copies are nonnegative integers whose entry indices are at least `J_- W`.

* `cnegSGridBad`: some used positive or negative upper coordinate lies in a bad cell;
* `cnegSIdxChange`: a translate `y + w`, `w ≤ w_max`, changes the frozen index of some copy;
* `cnegS_box_rep`: the representation.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Some used positive or negative upper coordinate of some copy lies in a bad grid cell. -/
def cnegSGridBad {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ) {R : ℕ}
    (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jt Jm : ℕ) (y : ℤ) : Prop :=
  csmp4GridBad pp (1 : Fld β) ε N hR cellBad Jt y ∨
    ∃ i j, ∃ k : Fin (cnegUpperCount sh ε N), cnegHm β ε N + (k : ℕ) ≤ Jm ∧
      csmp4GridIdx R hR (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N)
        (csmp4V pp i j (y : ℝ))) ∈ cellBad

/-- A translate `y + w`, `w ≤ w_max`, of some copy changes its frozen index. -/
def cnegSIdxChange {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (Jm W wmax : ℕ) (y : ℤ) :
    Prop :=
  ∃ i j, ∃ w ≤ wmax, cnegSIdx (β := β) Jm W (csmp4V pp i j ((y + w : ℤ) : ℝ)) ≠
    cnegSIdx Jm W (csmp4V pp i j (y : ℝ))

theorem cnegS_rep_mono {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err err' : ℝ}
    (h : CNegLocalRep sh ε N k θ en Y G J err) (hle : err ≤ err') :
    CNegLocalRep sh ε N k θ en Y G J err' := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  exact ⟨data, hd, tw, htw, f, hf, term, hterm, hb.trans hle⟩

open Classical in
/-- Paper: c:arithmetic-sampling, case (B), the local representation in one box. -/
theorem cnegS_box_rep (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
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
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cnegSAct lam sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) ((A₀ + n : ℤ) : ℝ)) :
    CNegLocalRep sh ε N k θ pp.jj Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => cnegSGridBad pp ε N hR cellBad Jt Jm (A₀ + n))).card : ℝ) / Y +
        Wmax * ((((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp ((1 : Fld β) : ℝ)
          (Jt * csampW β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ) +
          (((Finset.range L).filter (fun n : ℕ => cnegSIdxChange pp Jm (csampW β ε N)
            (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ)) / Y) := by
  have hβ : 1 < β := hP.2.1
  have hc1 : ((1 : Fld β) : ℝ) = 1 := by simp
  set wmax := ⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N with hwmax
  set W := csampW β ε N with hWd
  set Gt : ℤ → ℂ := fun z => cnegSGt lam sh ε N θ pp.jj Q₀ (fun i => (pp.mm i : ℝ))
    (csmp4V pp) hR read Jt Jm (z : ℝ) with hGtd
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => cnegSGt_norm lam sh ε N θ pp.jj Q₀ _ _ hR read Jt Jm _
  set chg : ℤ → Prop := fun y => csmp4TermChange pp ((1 : Fld β) : ℝ) (Jt * W) wmax y ∨
    cnegSIdxChange pp Jm W wmax y with hchg
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ => chg (A₀ + n))).image
      (fun n : ℕ => A₀ + n) with hE
  have hcore := cnegS_rep_core (k := k) (θ := θ) (en := pp.jj) hY hY1 pp A₀ hA₀ L bad E U w hw
    hWmax hPLH Gt hGt (htr Gt hGt)
    (fun y => cnegSTermC sh ε N θ pp.jj (csmp4V pp) Jt (y : ℝ))
    (fun y => cnegSTermC_norm sh ε N θ pp.jj (csmp4V pp) Jt (y : ℝ))
    (fun y u => csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ) ((pp.Dst * u : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hQ₀)
    (fun y => cnegSF lam sh ε N θ pp.jj (csmp4V pp) hR read Jt Jm (y : ℝ))
    (fun y b j => ⟨cnegSFup_grid lam sh ε N hR read Jt Jm _ _ b.2,
      cnegSFup_norm lam sh ε N hR read Jt Jm _ _ b.2⟩) ?_ G hG
  · refine cnegS_rep_mono hcore ?_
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
      refine cnegS_Gt_eq_act hP hd hcode lam sh ε N θ pp.jj Q₀ _ _ hR read cellBad hread hWdec Jt
        Jm hHJ hJ hHm hJm hA hAm hW0 hr₀ _ vz hvz hvz0 (fun i j => ?_) ?_ ?_
      · rw [← hvz]; exact hent i j _ hz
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
    have hY0 : 0 < Y := hY1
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
    show cnegSGt lam sh ε N θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) hR read Jt Jm
        (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) = _
    rw [hcast]
    refine cnegS_Gt_factor lam sh ε N θ pp.jj Q₀ _ _ hR read Jt Jm _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · intro i j
      unfold csmp4V
      rw [csmp2PolyX_eval]
    · rw [csmp4_twist_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      ring
    · intro i j
      have h := csmp4_term_eq (x := csmp4V pp i j ((A₀ + n : ℤ) : ℝ) / ((1 : Fld β) : ℝ))
        (x' := csmp4V pp i j (((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) +
          ((pp.Dst * u : ℕ) : ℝ) * (((t : ℕ) : ℤ) : ℝ))) / ((1 : Fld β) : ℝ))
        (h := Jt * W) hβ (fun l hl => by
          by_contra hne
          apply hnot
          left
          refine ⟨i, j, x + pp.Dst * u * t, hwle, l, hl, ?_⟩
          rw [hcast2]
          exact hne)
      rw [hc1, div_one, div_one] at h
      exact h
    · intro i j
      by_contra hne
      apply hnot
      right
      refine ⟨i, j, x + pp.Dst * u * t, hwle, ?_⟩
      rw [hcast2]
      exact hne

end GelfondSarnak.PisotNumeration
