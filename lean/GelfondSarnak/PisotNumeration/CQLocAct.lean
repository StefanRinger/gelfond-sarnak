import GelfondSarnak.PisotNumeration.CQLocProd

/-!
# Paired quadratic words: the grid version is the actual summand where readings are good

Paper, proof of Proposition `c:quadratic-sampling`: where every used positive and mirror upper
word is read correctly from its grid cell and the deep tail is given by the frozen index and the
mirror word of the last label, the paired lower places, the paired upper windows, the deep
negative tail and the positive terminal digits recompose the score `S` (`cqloc_score_split`):
`G̃(z)` is the actual summand (`CQuadData.cqloc_Gt_eq_act`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

theorem cqloc_one_div {β : ℝ} [Fact (IsIntegral ℤ β)] (x : ℝ) : x / ((1 : Fld β) : ℝ) = x := by
  simp

/-- The single used label `J_t = H + 1 + k`. -/
theorem cqloc_sum_last {n H Jt : ℕ} (hHJ : H + 1 ≤ Jt) (hJ : Jt ≤ H + n) (s : ℕ → ℝ) :
    ∑ k : Fin n, (if H + 1 + (k : ℕ) = Jt then s k else 0) = s (Jt - H - 1) := by
  have hk : Jt - H - 1 < n := by omega
  rw [Finset.sum_eq_single (⟨Jt - H - 1, hk⟩ : Fin n)]
  · simp only [show H + 1 + (Jt - H - 1) = Jt by omega, ↓reduceIte]
  · intro k _ hne
    have : H + 1 + (k : ℕ) ≠ Jt := by
      intro h
      apply hne
      ext
      simp only
      omega
    simp only [this, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

namespace CQuadData

variable (q : CQuadData)

/-- Paper: c:quadratic-sampling. Where all readings are correct, the grid version of the
paired summand is the actual summand. -/
theorem cqloc_Gt_eq_act (sh : CSampLocalShape q.β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (readP : (Fin (dimP q.β) → Fin R) → List ℕ)
    (readM : ℕ → (Fin (dimP q.β) → Fin R) → List ℕ) (I : ℝ → ℤ) (Φ : ℤ → List ℕ → ℕ)
    (Jt : ℕ) (hA1 : 1 ≤ csampA1 q.β) (hA : csampA1 q.β ≤ csampH q.β ε N)
    (hW0 : 0 < csampW q.β ε N)
    (hr₀ : ∃ r₀, csampA1 q.β < r₀ ∧ r₀ ≤ csampH q.β ε N ∧
      r₀ * csampW q.β ε N = csampK q.β ε N + csampW q.β ε N)
    (hHJ : csampH q.β ε N + 1 ≤ Jt) (hJ : Jt ≤ csampH q.β ε N + clocUpperCount sh ε N) (z : ℝ)
    (hnat : ∀ i j, ∃ n : ℕ, V i j z = n)
    (hP : ∀ i j (k : Fin (clocUpperCount sh ε N)), csampH q.β ε N + 1 + (k : ℕ) ≤ Jt →
      readP (csmp4GridIdx R hR (physPoint q.β
        (-(V i j z / q.β ^ (clocUpperB (β := q.β) ε N k))))) =
        clocWord q.β (V i j z) ((csampH q.β ε N + 1 + k) * csampW q.β ε N) (csampW q.β ε N))
    (hM : ∀ i j (k : Fin (clocUpperCount sh ε N)), csampH q.β ε N + 1 + (k : ℕ) ≤ Jt →
      readM (csampH q.β ε N + 1 + k) (csmp4GridIdx R hR (physPoint q.β
        (-(V i j z / q.β ^ (clocUpperB (β := q.β) ε N k))))) =
        cqlocMirWord q.β (V i j z) (csampH q.β ε N + 1 + k) (csampW q.β ε N))
    (hΦ : ∀ i j, Φ (I (V i j z)) (cqlocMirWord q.β (V i j z) Jt (csampW q.β ε N)) =
      cqlocNegTerm q.β (V i j z) (Jt * csampW q.β ε N - 1)) :
    cqlocGt sh ε N θ en Q₀ mm V hR readP readM I Φ Jt z = cqlocAct sh θ en Q₀ mm V z := by
  have hβ := q.one_lt
  set W := csampW q.β ε N with hWd
  set H := csampH q.β ε N with hHd
  set ϑ : Fin sh.ng → Fin sh.nS → ℝ := fun i j => ccharSign i * θ (en j) with hϑ
  have hpos : ∀ i j, 0 ≤ V i j z := fun i j => by
    obtain ⟨n, hn⟩ := hnat i j; rw [hn]; exact Nat.cast_nonneg n
  -- lower factors
  have hL : ∏ i, ∏ j, cqlocLowerValue q.β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j)))
        (V i j z) =
      e (∑ i, ∑ j, ϑ i j * (((∑ l ∈ range (H * W), digitAt q.β (V i j z) l : ℕ) : ℝ) +
        ((∑ l ∈ range (H * W - 1), ccharNegDigit q.β (V i j z) l : ℕ) : ℝ))) := by
    rw [← csmp4_e_prod_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    exact cqloc_lower_eq hβ sh.g₀ i ε N _ (hpos i j) hA1 hA hW0 hr₀
  -- upper factors
  have hU : ∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      cqlocFup hR readP readM (Φ (I (V b.1 j z))) H Jt (ccharSign b.1 * θ (en j)) b.2
        (fun m => V b.1 j z * clocUpperV (1 : Fld q.β) ε N b m) =
      e (∑ i, ∑ j, ϑ i j * (∑ r ∈ Ioc H Jt, (((clocWord q.β (V i j z) (r * W) W).sum : ℝ) +
        ((cqlocMirWord q.β (V i j z) r W).sum : ℝ)) +
        (cqlocNegTerm q.β (V i j z) (Jt * W - 1) : ℝ))) := by
    rw [Fintype.prod_prod_type, ← csmp4_e_prod_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold cqlocFup
    rw [← e_sum]
    congr 1
    have hpt : ∀ k : Fin (clocUpperCount sh ε N),
        (fun m => V i j z * clocUpperV (1 : Fld q.β) ε N (i, k) m) =
          physPoint q.β (-(V i j z / q.β ^ (clocUpperB (β := q.β) ε N k))) := by
      intro k
      unfold clocUpperV
      rw [csmp4_upperV_mul, cqloc_one_div]
    simp only [hpt, Finset.sum_add_distrib]
    have hk1 : ∀ k : Fin (clocUpperCount sh ε N),
        (if H + 1 + (k : ℕ) ≤ Jt then ϑ i j * (((readP (csmp4GridIdx R hR (physPoint q.β
          (-(V i j z / q.β ^ (clocUpperB (β := q.β) ε N k)))))).sum : ℝ) +
          ((readM (H + 1 + k) (csmp4GridIdx R hR (physPoint q.β
          (-(V i j z / q.β ^ (clocUpperB (β := q.β) ε N k)))))).sum : ℝ)) else 0) =
        (if H + 1 + (k : ℕ) ≤ Jt then (fun r => ϑ i j * (((clocWord q.β (V i j z) (r * W) W).sum
          : ℝ) + ((cqlocMirWord q.β (V i j z) r W).sum : ℝ))) (H + 1 + k) else 0) := by
      intro k
      split_ifs with hkJ
      · rw [hP i j k hkJ, hM i j k hkJ]
      · rfl
    have hk2 : ∀ k : Fin (clocUpperCount sh ε N),
        (if H + 1 + (k : ℕ) = Jt then ϑ i j * (Φ (I (V i j z)) (readM (H + 1 + k)
          (csmp4GridIdx R hR (physPoint q.β
          (-(V i j z / q.β ^ (clocUpperB (β := q.β) ε N k)))))) : ℝ) else 0) =
        (if H + 1 + (k : ℕ) = Jt then (fun _ : ℕ => ϑ i j *
          (cqlocNegTerm q.β (V i j z) (Jt * W - 1) : ℝ)) k else 0) := by
      intro k
      split_ifs with hkJ
      · rw [hM i j k (le_of_eq hkJ), hkJ, hΦ]
      · rfl
    rw [Finset.sum_congr rfl fun k _ => hk1 k, Finset.sum_congr rfl fun k _ => hk2 k,
      csmp4_upper_sum (fun r => ϑ i j * (((clocWord q.β (V i j z) (r * W) W).sum : ℝ) +
        ((cqlocMirWord q.β (V i j z) r W).sum : ℝ))) H Jt _ hJ,
      cqloc_sum_last hHJ hJ (fun _ : ℕ => ϑ i j * (cqlocNegTerm q.β (V i j z) (Jt * W - 1) : ℝ)),
      ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  -- the product
  rw [show cqlocGt sh ε N θ en Q₀ mm V hR readP readM I Φ Jt z =
      e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
        (∏ i, ∏ j, cqlocLowerValue q.β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j)))
          (V i j z)) *
        (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
          cqlocFup hR readP readM (Φ (I (V b.1 j z))) H Jt (ccharSign b.1 * θ (en j)) b.2
            (fun m => V b.1 j z * clocUpperV (1 : Fld q.β) ε N b m)) *
        (∏ i, ∏ j, e (ϑ i j * (csmp4Term q.β (V i j z) (Jt * W) : ℝ))) by
      unfold cqlocGt; simp only [cqloc_one_div]; rfl,
    hL, hU, csmp4_e_prod_prod, ← e_add, ← e_add, ← e_add]
  unfold cqlocAct
  rw [← e_sum]
  congr 1
  have hsplit : ∀ i j, (cqlocScore q.β (V i j z) : ℝ) =
      (((∑ l ∈ range (H * W), digitAt q.β (V i j z) l : ℕ) : ℝ) +
        ((∑ l ∈ range (H * W - 1), ccharNegDigit q.β (V i j z) l : ℕ) : ℝ)) +
      (∑ r ∈ Ioc H Jt, (((clocWord q.β (V i j z) (r * W) W).sum : ℝ) +
        ((cqlocMirWord q.β (V i j z) r W).sum : ℝ)) +
        (cqlocNegTerm q.β (V i j z) (Jt * W - 1) : ℝ)) +
      (csmp4Term q.β (V i j z) (Jt * W) : ℝ) := by
    intro i j
    obtain ⟨n, hn⟩ := hnat i j
    rw [hn]
    have h1 := q.cqloc_score_split n (W := W) (H := H) (Jt := Jt) hW0 (le_trans hA1 hA)
      (by omega)
    have h2 : ((cquadS q.β n : ℤ) : ℝ) = (cqlocScore q.β n : ℝ) := by
      rw [cqloc_cquadS_eq]; push_cast; rfl
    rw [← h2, h1]
    ring
  have hrhs : ∀ i, ccharSign i * (Q₀.eval (mm i * z) +
      ∑ j, θ (en j) * (cqlocScore q.β (V i j z) : ℝ)) =
      ccharSign i * Q₀.eval (mm i * z) + ∑ j, ϑ i j * (cqlocScore q.β (V i j z) : ℝ) := by
    intro i
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hϑ]
    ring
  rw [Finset.sum_congr rfl fun i _ => hrhs i]
  simp only [hsplit, mul_add, Finset.sum_add_distrib]
  ring

end CQuadData

end GelfondSarnak.PisotNumeration
