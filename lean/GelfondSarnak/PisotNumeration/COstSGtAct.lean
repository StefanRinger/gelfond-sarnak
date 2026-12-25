import GelfondSarnak.PisotNumeration.COstSGt
import GelfondSarnak.PisotNumeration.CSmp4Prod
import GelfondSarnak.PisotNumeration.COstSWin

/-!
# Ostrowski sampling: the grid version equals the summand off the bad cells

Paper, proof of Proposition `c:ostrowski-sampling`: the Ostrowski digit sum of `R_ij(z)` is
the first prefix (the lower windows, `c:ostrowski-local`), plus the upper windows
`[h_{r−1}, h_r)`, `H < r ≤ J_t`, read off the grid at `R_ij(z) b_{h_r}` when this point is not
`1/R`-close to a cell frontier (`costs_read`), plus the high word.

* `costs_e_sum`, `costs_reindex`: bookkeeping;
* `costs_upper_read`: the grid reading of one used upper window;
* `costs_Gt_eq_act`: `G̃(z)` equals the actual summand `∏_i e(±(Q_0(m_i z) + ∑_j θ_j z(R_ij(z))))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

theorem costs_e_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, GelfondSarnak.e (f i) = GelfondSarnak.e (∑ i ∈ s, f i) := by
  have := costs_eR_sum s f
  simp only [eR_eq_e] at this
  exact this

/-- The used upper labels `k < m − H` with `H + 1 + k ≤ J_t` are the windows `H < r ≤ J_t`. -/
theorem costs_reindex (UC H Jt : ℕ) (hJ : Jt ≤ H + UC) (g : ℕ → ℝ) :
    ∑ k : Fin UC, (if H + 1 + (k : ℕ) ≤ Jt then g (H + 1 + k) else 0) =
      ∑ r ∈ Ioc H Jt, g r := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if H + 1 + k ≤ Jt then g (H + 1 + k) else 0) UC,
    ← sum_filter]
  have hf : (range UC).filter (fun k => H + 1 + k ≤ Jt) = range (Jt - H) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hf]
  have h2 : Ioc H Jt = Ico (H + 1) (Jt + 1) := by
    ext r; simp only [mem_Ioc, mem_Ico]; omega
  rw [h2, sum_Ico_eq_sum_range, show Jt + 1 - (H + 1) = Jt - H by omega]

/-- Paper: c:ostrowski-sampling. The grid reading of a used upper window at `v b_{h}`. -/
theorem costs_upper_read (hb : Bounded a A) {lo hi R : ℕ} (hR : 0 < R) (hlo : 1 ≤ lo)
    (hloh : lo < hi) (v : ℕ)
    (hnear : (v : ℝ) • bvec a hi ∉ costlNearB a lo hi (1 / R)) :
    costsReadSum a lo hi R hR (fun m => (v : ℝ) * bvec a hi m) =
      ∑ l ∈ Ico lo hi, digit a l v := by
  obtain ⟨n, hn⟩ := costs_torus_lift' (a := a) hi (v : ℤ)
  have hp : (fun m => (v : ℝ) * bvec a hi m) = (v : ℝ) • bvec a hi := by
    funext m; simp [Pi.smul_apply, smul_eq_mul]
  rw [hp]
  have hn' : (alpha a * (v : ℝ)) • lvec a hi - (v : ℝ) • bvec a hi = castZ2 n := by
    simpa using hn
  rw [← costs_read hb hlo hloh hR _ _ n hn' hnear, costs_word_sum]
  exact sum_congr rfl fun l _ => cost_circDigit_alpha hb v l

variable (a) {sh : COstLShape} (pp : COstSPoly sh) (ε N : ℝ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ)
  {R : ℕ} (hR : 0 < R) (Jt : ℕ)

/-- Paper: c:ostrowski-sampling. Off the near-boundary points of the used upper windows, the
grid version is the actual summand. -/
theorem costs_Gt_eq_act (hb : Bounded a A) (hQ : (A : ℝ) + 1 < costlQ ε N)
    (hH : 1 ≤ costlH ε) (hHJ : costlH ε ≤ Jt) (hJ : Jt ≤ costlH ε + costlUpperCount sh ε)
    (n : ℤ) (hVN : ∀ i j, ((costsVN pp i j n : ℕ) : ℝ) = costsVR pp i j n)
    (hgood : ∀ i j (k : Fin (costlUpperCount sh ε)), costlH ε + 1 + (k : ℕ) ≤ Jt →
      ((costsVN pp i j n : ℕ) : ℝ) • bvec a (costlh a ε N (costlH ε + 1 + k)) ∉
        costlNearB a (costlh a ε N (costlH ε + k)) (costlh a ε N (costlH ε + 1 + k)) (1 / R)) :
    costsGt a pp ε N θ Q₀ hR Jt n = costsAct a pp θ Q₀ n := by
  set H := costlH ε with hHd
  set h := costlh a ε N with hhd
  have hsm : StrictMono h := costs_h_strictMono hb hQ
  have hmono : Monotone h := hsm.monotone
  have hQ1 : 1 < costlQ ε N := by
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    linarith
  have hh1 : ∀ r, 1 ≤ r → 1 ≤ h r := fun r hr =>
    (costl_first_bounds hb (one_lt_pow₀ hQ1 (by omega))).1
  set v : Fin sh.ng → Fin sh.nS → ℕ := fun i j => costsVN pp i j n with hv
  set ϑ : Fin sh.ng → Fin sh.nS → ℝ := fun i j => ccharSign i * θ (pp.jj j) with hϑ
  -- lower factors
  have hL : ∏ i, ∏ j, costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (pp.jj j)))
      (costsVR pp i j n) =
      GelfondSarnak.e (∑ i, ∑ j, ϑ i j * ((∑ l ∈ range (h H), digit a l (v i j) : ℕ) : ℝ)) := by
    rw [← csmp4_e_prod_prod]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [costs_lower_value hmono hH, eR_eq_e, ← hVN i j, costs_costcZ_int hb]
  -- upper factors
  have hU : ∏ b : Fin sh.ng × Fin (costlUpperCount sh ε), ∏ j,
      costsFup a ε N hR Jt (ccharSign b.1 * θ (pp.jj j)) b.2
        (fun m => costsVR pp b.1 j n * costlUpperV a sh ε N b m) =
      GelfondSarnak.e (∑ i, ∑ j, ϑ i j *
        ((∑ l ∈ Ico (h H) (h Jt), digit a l (v i j) : ℕ) : ℝ)) := by
    rw [Fintype.prod_prod_type, ← csmp4_e_prod_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    unfold costsFup
    rw [costs_e_sum]
    congr 1
    have hk : ∀ k : Fin (costlUpperCount sh ε),
        (if H + 1 + (k : ℕ) ≤ Jt then ϑ i j * (costsReadSum a (h (H + k)) (h (H + 1 + k)) R hR
          (fun m => costsVR pp i j n * costlUpperV a sh ε N (i, k) m) : ℝ) else 0) =
        (if H + 1 + (k : ℕ) ≤ Jt then ϑ i j *
          ((∑ l ∈ Ico (h (H + 1 + k - 1)) (h (H + 1 + k)), digit a l (v i j) : ℕ) : ℝ)
          else 0) := by
      intro k
      split_ifs with hkJ
      · congr 2
        rw [show H + 1 + (k : ℕ) - 1 = H + k by omega]
        have e1 : (fun m => costsVR pp i j n * costlUpperV a sh ε N (i, k) m) =
            (fun m => ((v i j : ℕ) : ℝ) * bvec a (h (H + 1 + k)) m) := by
          funext m
          rw [hv]; simp only
          rw [hVN i j]
          rfl
        rw [e1]
        exact costs_upper_read hb hR (hh1 _ (by omega)) (hsm (by omega)) _ (hgood i j k hkJ)
      · rfl
    rw [sum_congr rfl fun k _ => hk k]
    rw [costs_reindex (costlUpperCount sh ε) H Jt hJ (fun r => ϑ i j *
      ((∑ l ∈ Ico (h (r - 1)) (h r), digit a l (v i j) : ℕ) : ℝ))]
    rw [← mul_sum]
    congr 1
    rw [← Nat.cast_sum, costs_windows_sum h hmono (fun l => digit a l (v i j)) H Jt hHJ]
  -- high words
  have hHi : ∏ i, ∏ j, GelfondSarnak.e (ccharSign i * θ (pp.jj j) *
      costsHigh a (h Jt) (costsVN pp i j n)) =
      GelfondSarnak.e (∑ i, ∑ j, ϑ i j * costsHigh a (h Jt) (v i j)) := by
    rw [← csmp4_e_prod_prod]
  unfold costsGt costsAct
  rw [hL, hU, hHi, costs_e_sum, ← GelfondSarnak.e_add, ← GelfondSarnak.e_add,
    ← GelfondSarnak.e_add]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [add_assoc, add_assoc, ← sum_add_distrib, ← sum_add_distrib, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hle : h H ≤ h Jt := hmono hHJ
  simp only [hϑ, hv, costsHigh]
  push_cast
  rw [← sum_range_add_sum_Ico _ hle]
  ring

end GelfondSarnak.PisotNumeration.COst
