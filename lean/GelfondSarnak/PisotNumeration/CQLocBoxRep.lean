import GelfondSarnak.PisotNumeration.CQLocCore
import GelfondSarnak.PisotNumeration.CQLocAct
import GelfondSarnak.PisotNumeration.CQLocIdx
import GelfondSarnak.PisotNumeration.CSmp4BoxRep

/-!
# Paired quadratic words: the local representation in one box

Paper, proof of Proposition `c:quadratic-sampling`, as `csmp4_box_rep` (`c:arithmetic-sampling`):
in one box, the translation lemma, the four tests on the retained atoms, the paired grid version of
the summand and the deletion of the terminal changes and of the frozen-index changes give the
paired local representation, with error

  `e₀ + 2 #{grid-bad points}/Y + W_max (#{terminal changes} + #{index changes})/Y`.

The grid-bad points are those for which some used upper coordinate `p_{(r+1)W}(R_ij(y))` lies in a
bad cell of the positive reading or of the mirror reading of the label `r`.

* `cqlocGridBad`, `cqlocIdxChange`, `CQuadData.cqloc_box_rep`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Some used upper coordinate of some copy lies in a bad cell of the positive reading or of the
mirror reading of its label. -/
def cqlocGridBad {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ) {R : ℕ} (hR : 0 < R)
    (badP : Set (Fin (dimP β) → Fin R)) (badM : ℕ → Set (Fin (dimP β) → Fin R)) (Jt : ℕ)
    (y : ℤ) : Prop :=
  ∃ i j, ∃ k : Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧
    (csmp4GridIdx R hR (physPoint β (-(csmp4V pp i j (y : ℝ) /
      β ^ (clocUpperB (β := β) ε N k)))) ∈ badP ∨
     csmp4GridIdx R hR (physPoint β (-(csmp4V pp i j (y : ℝ) /
      β ^ (clocUpperB (β := β) ε N k)))) ∈ badM (csampH β ε N + 1 + k))

/-- A translate `y + w`, `w ≤ w_max`, of some copy changes the frozen index `⌊4R_ij/β^L⌋`. -/
def cqlocIdxChange {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (L wmax : ℕ) (y : ℤ) : Prop :=
  ∃ i j, ∃ w ≤ wmax,
    cqlocIdx β L (csmp4V pp i j ((y + w : ℤ) : ℝ)) ≠ cqlocIdx β L (csmp4V pp i j (y : ℝ))

theorem cqloc_rep_mono {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err err' : ℝ}
    (h : CQuadLocalRep sh ε N k θ en Y G J err) (hle : err ≤ err') :
    CQuadLocalRep sh ε N k θ en Y G J err' := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  exact ⟨data, hd, tw, htw, f, hf, term, hterm, hb.trans hle⟩

theorem cqloc_lowerValue_norm {ng : ℕ} (g₀ i : Fin ng) (ε N ϑ v : ℝ) :
    ‖cqlocLowerValue β g₀ ε N i (cqlocLower ϑ) v‖ ≤ 1 := by
  unfold cqlocLowerValue cqlocLower
  simp only [eR_eq_e]
  rw [norm_mul, norm_mul, norm_prod, norm_e]
  have h1 : ∏ r ∈ clocDiscSet β g₀ ε N i, ‖e (ϑ * (((clocWord β v (r * csampW β ε N)
      (csampW β ε N)).sum : ℝ) + ((cqlocMirWord β v r (csampW β ε N)).sum : ℝ)))‖ = 1 :=
    Finset.prod_eq_one fun r _ => norm_e _
  rw [h1, one_mul, one_mul]
  split_ifs
  · rw [norm_e]
  · rw [norm_one]

theorem cqlocGt_norm' (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (readP : (Fin (dimP β) → Fin R) → List ℕ)
    (readM : ℕ → (Fin (dimP β) → Fin R) → List ℕ) (I : ℝ → ℤ) (Φ : ℤ → List ℕ → ℕ) (Jt : ℕ)
    (z : ℝ) : ‖cqlocGt sh ε N θ en Q₀ mm V hR readP readM I Φ Jt z‖ ≤ 1 := by
  unfold cqlocGt
  have hp : ∀ {ι : Type} [Fintype ι] (F : ι → ℂ), (∀ a, ‖F a‖ ≤ 1) → ‖∏ a, F a‖ ≤ 1 :=
    fun F hF => by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hF a
  rw [norm_mul, norm_mul, norm_mul, norm_e]
  have a2 := hp _ fun i => hp _ fun j =>
    cqloc_lowerValue_norm (β := β) sh.g₀ i ε N (ccharSign i * θ (en j)) (V i j z)
  have a3 := hp (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) _ fun b => hp _ fun j =>
    cqlocFup_norm hR readP readM (Φ (I (V b.1 j z))) (csampH β ε N) Jt
    (ccharSign b.1 * θ (en j)) b.2 (fun m => V b.1 j z * clocUpperV (1 : Fld β) ε N b m)
  have a4 := hp _ fun i => hp _ fun j => (show ‖e (ccharSign i * θ (en j) *
    (csmp4Term β (V i j z / ((1 : Fld β) : ℝ)) (Jt * csampW β ε N) : ℝ))‖ ≤ 1 by rw [norm_e])
  have n3 := norm_nonneg (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      cqlocFup hR readP readM (Φ (I (V b.1 j z))) (csampH β ε N) Jt (ccharSign b.1 * θ (en j))
        b.2 (fun m => V b.1 j z * clocUpperV (1 : Fld β) ε N b m))
  have := mul_le_mul (mul_le_mul a2 a3 n3 zero_le_one) a4 (norm_nonneg _) (by norm_num)
  linarith

namespace CQuadData

variable (q : CQuadData)

open Classical in
/-- Paper: c:quadratic-sampling, the paired local representation in one box. -/
theorem cqloc_box_rep (hcode : CTorCodeStatement q.β) {sh : CSampLocalShape q.β} {ε N : ℝ}
    {k : ℕ} {θ : ℕ → ℝ} {Y : ℝ} (hY : 0 ≤ Y) (hY1 : 0 < Y)
    (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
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
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cqlocAct sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) ((A₀ + n : ℤ) : ℝ)) :
    CQuadLocalRep sh ε N k θ pp.jj Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => cqlocGridBad pp ε N hR badP badM Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * ((((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp 1
          (Jt * csampW q.β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N) (A₀ + n))).card : ℝ) +
          (((Finset.range L).filter (fun n : ℕ => cqlocIdxChange pp (Jt * csampW q.β ε N - 1)
          (⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N) (A₀ + n))).card : ℝ)) / Y) := by
  have hβ := q.one_lt
  set W := csampW q.β ε N with hWd
  set wmax := ⌊N ^ 2⌋₊ + pp.Dst * U * csampT q.β ε N with hwmax
  set Lt := Jt * W - 1 with hLt
  set Ix : ℝ → ℤ := cqlocIdx q.β Lt with hIx
  set Φ : ℤ → List ℕ → ℕ := cqlocPhi q.β Lt W Jt with hΦ
  set Gt : ℤ → ℂ := fun z => cqlocGt sh ε N θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
    hR readP readM Ix Φ Jt (z : ℝ) with hGtd
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => cqlocGt_norm' sh ε N θ pp.jj Q₀ _ _ hR readP readM Ix
    Φ Jt _
  set Ch : ℤ → Prop := fun y => csmp4TermChange pp 1 (Jt * W) wmax y ∨
    cqlocIdxChange pp Lt wmax y with hCh
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ => Ch (A₀ + n))).image
      (fun n : ℕ => A₀ + n) with hE
  have hcore := cqloc_rep_core (k := k) (θ := θ) (en := pp.jj) hY hY1 pp A₀ hA₀ L bad E U w hw
    hWmax hPLH Gt hGt (htr Gt hGt)
    (fun y => csmp4TermC (1 : Fld q.β) sh ε N θ pp.jj (csmp4V pp) Jt (y : ℝ))
    (fun y => csmp4TermC_norm (1 : Fld q.β) sh ε N θ pp.jj (csmp4V pp) Jt (y : ℝ))
    (fun y u => csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ) ((pp.Dst * u : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hQ₀)
    (fun y b j => cqlocFup hR readP readM (Φ (Ix (csmp4V pp b.1 j (y : ℝ)))) (csampH q.β ε N) Jt
      (ccharSign b.1 * θ (pp.jj j)) b.2)
    (fun y b j => ⟨cqlocFup_grid hR readP readM _ _ Jt _ _,
      cqlocFup_norm hR readP readM _ _ Jt _ _⟩) ?_ G hG
  · refine cqloc_rep_mono hcore ?_
    have h1 : ((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card ≤
        ((Finset.range L).filter
          (fun n : ℕ => cqlocGridBad pp ε N hR badP badM Jt (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgb
      apply hn.2
      rw [hGact n (Finset.mem_range.mp hn.1)]
      symm
      refine q.cqloc_Gt_eq_act sh ε N θ pp.jj Q₀ _ _ hR readP readM Ix Φ Jt hA1 hA hW0 hr₀
        hHJ hJ _ (fun i j => hnat i j _ (by omega)) ?_ ?_ ?_
      · intro i j kk hkk
        have hnb : csmp4GridIdx _ hR (physPoint q.β (-(csmp4V pp i j ((A₀ + n : ℤ) : ℝ) /
            q.β ^ (clocUpperB (β := q.β) ε N kk)))) ∉ badP := fun hin =>
          hgb ⟨i, j, kk, hkk, Or.inl hin⟩
        obtain ⟨m, hm⟩ := hnat i j (A₀ + n) (by omega)
        have := csmp4_read_eq hcode hR readP badP hreadP (x := csmp4V pp i j ((A₀ + n : ℤ) : ℝ))
          (by rw [hm]; exact Nat.cast_nonneg m) (by unfold clocUpperB; nlinarith) hnb
        rw [this]
        congr 1
        unfold clocUpperB
        rw [← hWd, show (csampH q.β ε N + 1 + (kk : ℕ) + 1) * W - W =
          (csampH q.β ε N + 1 + kk) * W by rw [add_mul _ 1 W, one_mul, Nat.add_sub_cancel]]
      · intro i j kk hkk
        have hnb : csmp4GridIdx _ hR (physPoint q.β (-(csmp4V pp i j ((A₀ + n : ℤ) : ℝ) /
            q.β ^ (clocUpperB (β := q.β) ε N kk)))) ∉ badM (csampH q.β ε N + 1 + kk) :=
          fun hin => hgb ⟨i, j, kk, hkk, Or.inr hin⟩
        obtain ⟨m, hm⟩ := hnat i j (A₀ + n) (by omega)
        rw [hm] at hnb ⊢
        refine hreadM _ _ hnb m ?_
        have := csmp4_mem_cell _ hR (physPoint q.β (-((m : ℝ) /
          q.β ^ (clocUpperB (β := q.β) ε N kk))))
        unfold clocUpperB at this
        exact this
      · intro i j
        obtain ⟨m, hm⟩ := hnat i j (A₀ + n) (by omega)
        rw [hm]
        exact q.cqloc_phi_eq m htail
    have h2 : ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp 1
          (Jt * W) wmax (A₀ + n))).card +
        ((Finset.range L).filter (fun n : ℕ => cqlocIdxChange pp Lt wmax (A₀ + n))).card := by
      refine le_trans ?_ (Finset.card_union_le _ _)
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn
      obtain ⟨n', hn', he⟩ := Finset.mem_image.mp hn.2
      rw [Finset.mem_filter] at hn'
      have : n' = n := by omega
      rw [← this]
      rcases hn'.2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn'.1, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn'.1, h⟩)
    have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
    have h1' : (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) ≤ (((Finset.range L).filter
          (fun n : ℕ => cqlocGridBad pp ε N hR badP badM Jt (A₀ + n))).card : ℝ) := by
      exact_mod_cast h1
    have h2' : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp 1
          (Jt * W) wmax (A₀ + n))).card : ℝ) +
        (((Finset.range L).filter (fun n : ℕ => cqlocIdxChange pp Lt wmax (A₀ + n))).card
          : ℝ) := by exact_mod_cast h2
    have hY0 : 0 < Y := hY1
    have e1 : 2 * (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) / Y ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => cqlocGridBad pp ε N hR badP badM Jt (A₀ + n))).card : ℝ) / Y := by
      gcongr
    have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y ≤
        Wmax * ((((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp 1
          (Jt * W) wmax (A₀ + n))).card : ℝ) +
        (((Finset.range L).filter (fun n : ℕ => cqlocIdxChange pp Lt wmax (A₀ + n))).card
          : ℝ)) / Y := by
      gcongr
    linarith
  · -- the factorization on retained translates
    intro y hy hyE u hu1 huU x hx1 hxN t ht1 htT
    obtain ⟨n, hnL, -, rfl⟩ := csmp3Jg_mem hy
    have hnot : ¬ Ch (A₀ + n) := by
      intro hc
      exact hyE (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hnL, hc⟩, rfl⟩)
    have hnotT : ¬ csmp4TermChange pp 1 (Jt * W) wmax (A₀ + n) := fun h => hnot (Or.inl h)
    have hnotI : ¬ cqlocIdxChange pp Lt wmax (A₀ + n) := fun h => hnot (Or.inr h)
    have hwle : x + pp.Dst * u * t ≤ wmax := by
      have : pp.Dst * u * t ≤ pp.Dst * U * csampT q.β ε N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ huU) htT
      omega
    have hcast : (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) =
        ((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) + ((pp.Dst * u : ℕ) : ℝ) *
          (((t : ℕ) : ℤ) : ℝ)) := by
      push_cast; ring
    have hcast' : (((A₀ + n : ℤ) + ((x + pp.Dst * u * t : ℕ) : ℤ) : ℤ) : ℝ) =
        ((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) + ((pp.Dst * u : ℕ) : ℝ) *
          (((t : ℕ) : ℤ) : ℝ)) := by push_cast; ring
    show cqlocGt sh ε N θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) hR readP readM Ix Φ Jt
        (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) = _
    rw [hcast]
    refine cqloc_Gt_factor sh ε N θ pp.jj Q₀ _ _ hR readP readM Ix Φ Jt _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · intro i j
      unfold csmp4V
      rw [csmp2PolyX_eval]
    · rw [csmp4_twist_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      ring
    · intro i j
      refine csmp4_term_eq hβ fun l hl => ?_
      by_contra hne
      apply hnotT
      refine ⟨i, j, x + pp.Dst * u * t, hwle, l, hl, ?_⟩
      rw [hcast']
      exact hne
    · intro i j
      by_contra hne
      apply hnotI
      refine ⟨i, j, x + pp.Dst * u * t, hwle, ?_⟩
      rw [hcast']
      exact hne

end CQuadData

end GelfondSarnak.PisotNumeration
