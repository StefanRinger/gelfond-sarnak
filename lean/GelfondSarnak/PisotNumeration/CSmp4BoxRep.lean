import GelfondSarnak.PisotNumeration.CSmp4Prod

/-!
# The local representation in one box

Paper, proof of Proposition `c:arithmetic-sampling`: in one box (one interval `[A₀, A₀+L)`
and one choice of multipliers), the translation lemma, the four tests on the retained atoms,
the grid version of the summand and the deletion of the terminal changes give the local
representation, with error

  `e₀ + 2 #{grid-bad points}/Y + W_max #{terminal changes}/Y`.

* `csmp4V pp i j z = R_ij(z) = P(m_i z + j) + b_j` (in the coordinates of `csmp2PolyR`);
* `csmp4GridBad`: some used upper coordinate `p_{(r+1)W}(R_ij(y)/c)` lies in a bad cell;
* `csmp4TermChange`: some translate `y + w`, `w ≤ w_max`, changes a terminal digit;
* `csmp4_box_rep`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `R_ij(z) = P(m_i z + j) + b_j`. -/
def csmp4V {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (i : Fin sh.ng) (j : Fin sh.nS)
    (z : ℝ) : ℝ :=
  csmp2PolyR sh.s pp.a pp.Bp ((pp.mm i : ℝ) * z + pp.jj j) + pp.bsh (pp.jj j)

/-- A translate `y + w`, `w ≤ w_max`, of some copy changes a digit at a place `≥ h`. -/
def csmp4TermChange {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (c : ℝ) (h wmax : ℕ)
    (y : ℤ) : Prop :=
  ∃ i j, ∃ w ≤ wmax, ∃ l, h ≤ l ∧
    digitAt β (csmp4V pp i j ((y + w : ℤ) : ℝ) / c) l ≠ digitAt β (csmp4V pp i j (y : ℝ) / c) l

/-- Some used upper coordinate of some copy lies in a bad grid cell. -/
def csmp4GridBad {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (c : Fld β) (ε N : ℝ) {R : ℕ}
    (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jt : ℕ) (y : ℤ) : Prop :=
  ∃ i j, ∃ k : Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧
    csmp4GridIdx R hR (physPoint β (-((csmp4V pp i j (y : ℝ) / (c : ℝ)) /
      β ^ (clocUpperB (β := β) ε N k)))) ∈ cellBad

theorem csmp4_rep_mono {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err err' : ℝ}
    (h : CCharLocalRep c sh ε N k θ en Y G J err) (hle : err ≤ err') :
    CCharLocalRep c sh ε N k θ en Y G J err' := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  exact ⟨data, hd, tw, htw, f, hf, term, hterm, hb.trans hle⟩

open Classical in
/-- Paper: c:arithmetic-sampling, the local representation in one box. -/
theorem csmp4_box_rep (hβ : 1 < β) (hcode : CTorCodeStatement β) {c : Fld β}
    {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ} {Y : ℝ} (hY : 0 ≤ Y) (hY1 : 0 < Y)
    (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : PisotLocalHypotheses c sh ε N (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g)
    (Jt : ℕ) (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJ : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hpos : ∀ i j (z : ℤ), A₀ ≤ z → 0 ≤ csmp4V pp i j (z : ℝ) / (c : ℝ))
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      csmp4Act c sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) ((A₀ + n : ℤ) : ℝ)) :
    CCharLocalRep c sh ε N k θ pp.jj Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ) /
          Y) := by
  set wmax := ⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N with hwmax
  set Gt : ℤ → ℂ := fun z => csmp4Gt c sh ε N θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
    hR read Jt (z : ℝ) with hGtd
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => csmp4Gt_norm c sh ε N θ pp.jj Q₀ _ _ hR read Jt hA
    hW0 hr₀ _
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ =>
    csmp4TermChange pp (c : ℝ) (Jt * csampW β ε N) wmax (A₀ + n))).image
      (fun n : ℕ => A₀ + n) with hE
  have hcore := csmp4_rep_core (k := k) (θ := θ) (en := pp.jj) hY hY1 pp A₀ hA₀ L bad E U w hw
    hWmax hPLH Gt hGt (htr Gt hGt)
    (fun y => csmp4TermC c sh ε N θ pp.jj (csmp4V pp) Jt (y : ℝ))
    (fun y => csmp4TermC_norm c sh ε N θ pp.jj (csmp4V pp) Jt (y : ℝ))
    (fun y u => csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ) ((pp.Dst * u : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hQ₀)
    (fun b j => csmp4Fup hR read (csampH β ε N) Jt (ccharSign b.1 * θ (pp.jj j)) b.2)
    (fun b j => ⟨csmp4Fup_grid hR read _ Jt _ _, csmp4Fup_norm hR read _ Jt _ _⟩) ?_ G hG
  · refine csmp4_rep_mono hcore ?_
    have h1 : ((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card ≤
        ((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgb
      apply hn.2
      rw [hGact n (Finset.mem_range.mp hn.1)]
      symm
      refine csmp4_Gt_eq_act hβ hcode c sh ε N θ pp.jj Q₀ _ _ hR read cellBad hread Jt hA hW0
        hr₀ hHJ hJ _ (fun i j => hpos i j _ (by omega)) ?_
      intro i j kk hkk hin
      exact hgb ⟨i, j, kk, hkk, hin⟩
    have h2 : ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) wmax (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      obtain ⟨n', hn', he⟩ := Finset.mem_image.mp hn.2
      rw [Finset.mem_filter] at hn'
      have : n' = n := by omega
      rw [← this]
      exact hn'.2
    have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
    have h1' : (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) ≤ (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) := by
      exact_mod_cast h1
    have h2' : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) wmax (A₀ + n))).card : ℝ) := by exact_mod_cast h2
    have hY0 : 0 < Y := hY1
    have e1 : 2 * (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) / Y ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y := by
      gcongr
    have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y ≤
        Wmax * (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) wmax (A₀ + n))).card : ℝ) / Y := by
      gcongr
    linarith
  · -- the factorization on retained translates
    intro y hy hyE u hu1 huU x hx1 hxN t ht1 htT
    obtain ⟨n, hnL, -, rfl⟩ := csmp3Jg_mem hy
    have hnot : ¬ csmp4TermChange pp (c : ℝ) (Jt * csampW β ε N) wmax (A₀ + n) := by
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
    show csmp4Gt c sh ε N θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) hR read Jt
        (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) = _
    rw [hcast]
    refine csmp4_Gt_factor c sh ε N θ pp.jj Q₀ _ _ hR read Jt _ _ _ _ _ _ ?_ ?_ ?_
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
      apply hnot
      refine ⟨i, j, x + pp.Dst * u * t, hwle, l, hl, ?_⟩
      have : (((A₀ + n : ℤ) + ((x + pp.Dst * u * t : ℕ) : ℤ) : ℤ) : ℝ) =
          ((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) + ((pp.Dst * u : ℕ) : ℝ) *
            (((t : ℕ) : ℤ) : ℝ)) := by push_cast; ring
      rw [this]
      exact hne

end GelfondSarnak.PisotNumeration
