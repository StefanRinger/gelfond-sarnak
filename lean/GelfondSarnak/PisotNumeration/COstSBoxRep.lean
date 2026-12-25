import GelfondSarnak.PisotNumeration.COstSGtAct

/-!
# Ostrowski sampling: the local representation in one box

Paper, proof of Proposition `c:ostrowski-sampling`: "These replacements and exclusions are
made before adaptive translations." Given the weighted translation (error `e₀`) and the four
tests on the data measure of the retained points of a box `[A₀, A₀ + L)`, the normalized sum of
the actual summands admits the local representation `COstCharLocalRep` with error
`e₀ + 2 #(grid-bad points)/Y + W_max #(high-word changes)/Y`.

* `costsTermChange`: a translate `y + w`, `w ≤ w_max`, of some copy changes a digit at a place
  `≥ L` (the high word);
* `costsGridBad`: some used upper coordinate `R_ij(y) b_{h_r}` is `1/R`-close to a frontier;
* `costs_rep_mono`: enlarging the error;
* `costs_box_rep`: the representation in one box.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- A translate `y + w`, `w ≤ w_max`, of some copy changes a digit at a place `≥ L`. -/
def costsTermChange (a : ℕ → ℕ) {sh : COstLShape} (pp : COstSPoly sh) (L wmax : ℕ) (y : ℤ) :
    Prop :=
  ∃ i j, ∃ w ≤ wmax, ∃ l, L ≤ l ∧ digit a l (costsVN pp i j (y + w)) ≠ digit a l (costsVN pp i j y)

/-- Some used upper coordinate of some copy is `1/R`-close to a cell frontier. -/
def costsGridBad (a : ℕ → ℕ) {sh : COstLShape} (pp : COstSPoly sh) (ε N : ℝ) (R Jt : ℕ)
    (y : ℤ) : Prop :=
  ∃ i j, ∃ k : Fin (costlUpperCount sh ε), costlH ε + 1 + (k : ℕ) ≤ Jt ∧
    ((costsVN pp i j y : ℕ) : ℝ) • bvec a (costlh a ε N (costlH ε + 1 + k)) ∈
      costlNearB a (costlh a ε N (costlH ε + k)) (costlh a ε N (costlH ε + 1 + k)) (1 / R)

theorem costs_rep_mono {sh : COstLShape} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err err' : ℝ}
    (h : COstCharLocalRep a sh ε N k θ en Y G J err) (hle : err ≤ err') :
    COstCharLocalRep a sh ε N k θ en Y G J err' := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  exact ⟨data, hd, tw, htw, f, hf, term, hterm, hb.trans hle⟩

open Classical in
/-- Paper: c:ostrowski-sampling, the local representation in one box. -/
theorem costs_box_rep (hb : Bounded a A) {sh : COstLShape} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    (hQ : (A : ℝ) + 1 < costlQ ε N) (hH : 1 ≤ costlH ε) {Jt : ℕ} (hHJ : costlH ε ≤ Jt)
    (hJ : Jt ≤ costlH ε + costlUpperCount sh ε) {Y : ℝ} (hY : 0 ≤ Y)
    (pp : COstSPoly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hOLH : OstrowskiLocalHypotheses a sh ε N (costsData a pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈costlQ ε N ^ (5 : ℕ)⌉₊)
    (hVN : ∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat = costsAct a pp θ Q₀ (A₀ + n)) :
    COstCharLocalRep a sh ε N k θ pp.jj Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter (fun n : ℕ =>
          costsGridBad a pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange a pp
          (costlh a ε N Jt) (⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N) (A₀ + n))).card : ℝ) / Y) := by
  set R := ⌈costlQ ε N ^ (5 : ℕ)⌉₊ with hRd
  set wmax := ⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N with hwmax
  have hmono : Monotone (costlh a ε N) := (costs_h_strictMono hb hQ).monotone
  set Gt : ℤ → ℂ := fun z => costsGt a pp ε N θ Q₀ hR Jt z with hGtd
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => costsGt_norm a pp ε N θ Q₀ hR Jt hmono hH z
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ =>
    costsTermChange a pp (costlh a ε N Jt) wmax (A₀ + n))).image (fun n : ℕ => A₀ + n) with hE
  have hcore := costs_rep_core (k := k) (θ := θ) (en := pp.jj) hY pp A₀ hA₀ L bad E U w hw
    hWmax hOLH Gt hGt (htr Gt hGt)
    (fun y => costsTermC a pp ε N θ Jt y) (fun y => costsTermC_norm a pp ε N θ Jt y)
    (fun y u => csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ) ((pp.Bp * u : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hQ₀)
    (fun b j => costsFup a ε N hR Jt (ccharSign b.1 * θ (pp.jj j)) b.2)
    (fun b j => ⟨costsFup_grid a ε N hR Jt _ _, costsFup_norm a ε N hR Jt _ _⟩) ?_ G hG
  · refine costs_rep_mono hcore ?_
    have h1 : ((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card ≤
        ((Finset.range L).filter
          (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgb
      apply hn.2
      rw [hGact n (Finset.mem_range.mp hn.1)]
      symm
      refine costs_Gt_eq_act a pp ε N θ Q₀ hR Jt hb hQ hH hHJ hJ _
        (fun i j => hVN i j _ (by omega)) ?_
      intro i j kk hkk hin
      exact hgb ⟨i, j, kk, hkk, hin⟩
    have h2 : ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => costsTermChange a pp
          (costlh a ε N Jt) wmax (A₀ + n))).card := by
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
          (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n))).card : ℝ) := by
      exact_mod_cast h1
    have h2' : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => costsTermChange a pp
          (costlh a ε N Jt) wmax (A₀ + n))).card : ℝ) := by exact_mod_cast h2
    have e1 : 2 * (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) / Y ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n))).card : ℝ) / Y := by
      gcongr
    have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y ≤
        Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange a pp
          (costlh a ε N Jt) wmax (A₀ + n))).card : ℝ) / Y := by
      gcongr
    linarith
  · -- the factorization on retained translates
    intro y hy hyE u hu1 huU x hx1 hxN t ht1 htT
    obtain ⟨n, hnL, -, rfl⟩ := csmp3Jg_mem hy
    have hnot : ¬ costsTermChange a pp (costlh a ε N Jt) wmax (A₀ + n) := by
      intro hc
      exact hyE (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hnL, hc⟩, rfl⟩)
    have hwle : x + pp.Bp * u * t ≤ wmax := by
      have : pp.Bp * u * t ≤ pp.Bp * U * costlT ε N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ huU) htT
      omega
    have hz : A₀ + n + (x : ℤ) + (pp.Bp : ℤ) * (u : ℤ) * (t : ℤ) =
        A₀ + n + (x : ℕ) + ((pp.Bp * u : ℕ) : ℤ) * ((t : ℕ) : ℤ) := by push_cast; ring
    show costsGt a pp ε N θ Q₀ hR Jt (A₀ + n + (x : ℤ) + (pp.Bp : ℤ) * (u : ℤ) * (t : ℤ)) = _
    rw [hz]
    refine costs_Gt_factor a pp ε N θ Q₀ hR Jt _ _ _ _ _ ?_ ?_
    · rw [csmp4_twist_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      push_cast
      ring
    · intro i j
      refine costs_high_eq hb fun l hl => ?_
      by_contra hne
      apply hnot
      refine ⟨i, j, x + pp.Bp * u * t, hwle, l, hl, ?_⟩
      have : A₀ + n + ((x + pp.Bp * u * t : ℕ) : ℤ) =
          A₀ + n + (x : ℕ) + ((pp.Bp * u : ℕ) : ℤ) * ((t : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact hne

end GelfondSarnak.PisotNumeration.COst
