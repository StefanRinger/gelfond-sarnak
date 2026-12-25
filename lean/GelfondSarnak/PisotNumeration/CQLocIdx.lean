import GelfondSarnak.PisotNumeration.CQLocTail

/-!
# Paired quadratic words: the frozen index and the deep tail function

Paper, proof of Proposition `c:quadratic-sampling`, "the deep negative digits are frozen": with
`L = J_t W − 1`, the deep negative digit sum `∑_{j ≥ L} e_{−(j+1)}(v)` of an integer `v ≥ 0` is a
function `Φ(I, w)` of the frozen index `I = ⌊4v/β^L⌋` and of the mirror word `w` of the last
upper label (`CQuadData.cqloc_phi_eq`, from `cqloc_negTerm_eq`). Along a nondecreasing sequence
the index changes rarely (`cqloc_card_idx_change_le`).

* `cqlocIdx`, `cqloc_idx_mono`, `cqloc_card_idx_change_le`;
* `cqlocPhi`, `CQuadData.cqloc_mirWord_digits`, `CQuadData.cqloc_phi_eq`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- The frozen index `⌊4x/β^L⌋`. -/
def cqlocIdx (β : ℝ) (L : ℕ) (x : ℝ) : ℤ := ⌊4 * x / β ^ L⌋

theorem cqloc_idx_mono {β : ℝ} (hb : 0 < β) (L : ℕ) {x x' : ℝ} (h : x ≤ x') :
    cqlocIdx β L x ≤ cqlocIdx β L x' := by
  unfold cqlocIdx
  exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (pow_pos hb L).le)

/-- Paper: c:quadratic-sampling (the number of index changes). For a nondecreasing sequence `x`,
the number of `n < L` for which some `x(n + j)`, `j ≤ w`, has another frozen index than `x(n)` is
at most `w (4 (x(L+w) − x(0))/β^l + 1)`. -/
theorem cqloc_card_idx_change_le {β : ℝ} (hb : 0 < β) (x : ℕ → ℝ)
    (hmono : ∀ n n', n ≤ n' → x n ≤ x n') (l w L : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < L ∧ ∃ j ≤ w, cqlocIdx β l (x (n + j)) ≠ cqlocIdx β l (x n)) :
    (s.card : ℝ) ≤ (w : ℝ) * (4 * (x (L + w) - x 0) / β ^ l + 1) := by
  set g : ℕ → ℤ := fun n => cqlocIdx β l (x n) with hg
  have gmono : ∀ n n', n ≤ n' → g n ≤ g n' := fun n n' h => cqloc_idx_mono hb l (hmono n n' h)
  -- every counted `n` has `g(n + w) ≥ g(n) + 1`
  have hstep : ∀ n ∈ s, g n + 1 ≤ g (n + w) := by
    intro n hn
    obtain ⟨-, j, hj, hne⟩ := hs n hn
    have h1 : g n ≤ g (n + j) := gmono _ _ (Nat.le_add_right _ _)
    have h2 : g (n + j) ≤ g (n + w) := gmono _ _ (by omega)
    have h3 : g n ≠ g (n + j) := fun h => hne h.symm
    omega
  have hsub : s ⊆ range L := fun n hn => Finset.mem_range.2 (hs n hn).1
  -- the counted `n` contribute at least one each
  have hcount : (s.card : ℤ) ≤ ∑ n ∈ range L, (g (n + w) - g n) := by
    calc (s.card : ℤ) = ∑ _n ∈ s, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ n ∈ s, (g (n + w) - g n) := Finset.sum_le_sum fun n hn => by
          have := hstep n hn; omega
      _ ≤ ∑ n ∈ range L, (g (n + w) - g n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
            have := gmono n (n + w) (Nat.le_add_right _ _); omega
  -- telescoping
  have htel : ∑ n ∈ range L, (g (n + w) - g n) = ∑ k ∈ range w, (g (k + L) - g k) := by
    have e1 : ∀ n, g (n + w) - g n = ∑ k ∈ range w, (g (n + k + 1) - g (n + k)) := by
      intro n
      have := Finset.sum_range_sub (fun k => g (n + k)) w
      simp only [add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_assoc]
    have e2 : ∀ k, ∑ n ∈ range L, (g (n + k + 1) - g (n + k)) = g (k + L) - g k := by
      intro k
      have := Finset.sum_range_sub (fun n => g (n + k)) L
      simp only [zero_add] at this
      rw [add_comm k L, ← this]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show n + k + 1 = n + 1 + k by omega]
    rw [Finset.sum_congr rfl fun n _ => e1 n, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => e2 k
  have hbound : ∑ k ∈ range w, (g (k + L) - g k) ≤ (w : ℤ) * (g (L + w) - g 0) := by
    calc ∑ k ∈ range w, (g (k + L) - g k) ≤ ∑ _k ∈ range w, (g (L + w) - g 0) :=
          Finset.sum_le_sum fun k hk => by
            rw [Finset.mem_range] at hk
            have := gmono (k + L) (L + w) (by omega)
            have := gmono 0 k (Nat.zero_le _)
            omega
      _ = (w : ℤ) * (g (L + w) - g 0) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hZ : (s.card : ℤ) ≤ (w : ℤ) * (g (L + w) - g 0) := by
    rw [htel] at hcount; exact hcount.trans hbound
  have hR : (s.card : ℝ) ≤ (w : ℝ) * ((g (L + w) : ℝ) - (g 0 : ℝ)) := by exact_mod_cast hZ
  have hgap : (g (L + w) : ℝ) - (g 0 : ℝ) ≤ 4 * (x (L + w) - x 0) / β ^ l + 1 := by
    simp only [hg, cqlocIdx]
    have a1 := Int.floor_le (4 * x (L + w) / β ^ l)
    have a2 := Int.lt_floor_add_one (4 * x 0 / β ^ l)
    have e : 4 * (x (L + w) - x 0) / β ^ l = 4 * x (L + w) / β ^ l - 4 * x 0 / β ^ l := by
      ring
    rw [e]
    linarith
  exact hR.trans (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg w))

/-! ### The deep tail function -/

open Classical in
/-- The deep tail function `Φ(I, w)`: the deep negative digit sum `∑_{j ≥ L} e_{−(j+1)}(v)` of any
integer `v ≥ 0` with frozen index `I` and mirror word `w` at the label `J_t`. -/
def cqlocPhi (β : ℝ) [Fact (IsIntegral ℤ β)] (L W Jt : ℕ) (I : ℤ) (w : List ℕ) : ℕ :=
  if h : ∃ v : ℕ, cqlocIdx β L v = I ∧ cqlocMirWord β v Jt W = w then
    cqlocNegTerm β ((Classical.choose h : ℕ) : ℝ) L
  else 0

namespace CQuadData

variable (q : CQuadData)

/-- The mirror word of the label `J_t` lists the digits on `[−L, −L + W)`, `L = J_t W − 1`. -/
theorem cqloc_mirWord_digits {v₁ v₂ : ℕ} {Jt W : ℕ}
    (h : cqlocMirWord q.β v₁ Jt W = cqlocMirWord q.β v₂ Jt W) :
    ∀ i < W, cqDig q.β v₁ ((i : ℤ) - (Jt * W - 1 : ℕ)) =
      cqDig q.β v₂ ((i : ℤ) - (Jt * W - 1 : ℕ)) := by
  intro i hi
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  set L := Jt * W - 1 with hL
  have hshift : ∀ v : ℕ, cqDig q.β v ((i : ℤ) - L) = digitAt q.β ((v : ℝ) * q.β ^ L) i := by
    intro v
    have := cqloc_cqDig_shift hβ (Nat.cast_nonneg (α := ℝ) v) L ((i : ℤ) - L)
    rw [show (i : ℤ) - L + L = (i : ℤ) by ring] at this
    rw [← this, cqDig_eq_digitAt hβ (mul_nonneg (Nat.cast_nonneg _) (pow_pos hb0 _).le)]
  rw [hshift, hshift]
  unfold cqlocMirWord clocWord at h
  rw [← hL] at h
  have hj : W - 1 - i < W := by omega
  have h1 := congrArg (fun l => l[W - 1 - i]?) h
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some] at h1
  rw [show W - 1 - (W - 1 - i) = i by omega] at h1
  exact Option.some_injective _ h1

/-- Paper: c:quadratic-sampling. The deep negative digit sum of an integer `v ≥ 0` is the deep
tail function of its frozen index and of its mirror word at the label `J_t`, for `W` large
(`⌊β⌋ β^{−W}/(1 − 1/β) ≤ 1/2`). -/
theorem cqloc_phi_eq (v : ℕ) {Jt W : ℕ}
    (htail : (⌊q.β⌋₊ : ℝ) * ((1 / q.β) ^ W / (1 - 1 / q.β)) ≤ 1 / 2) :
    cqlocPhi q.β (Jt * W - 1) W Jt (cqlocIdx q.β (Jt * W - 1) v) (cqlocMirWord q.β v Jt W) =
      cqlocNegTerm q.β v (Jt * W - 1) := by
  have hex : ∃ v' : ℕ, cqlocIdx q.β (Jt * W - 1) v' = cqlocIdx q.β (Jt * W - 1) v ∧
      cqlocMirWord q.β v' Jt W = cqlocMirWord q.β v Jt W := ⟨v, rfl, rfl⟩
  unfold cqlocPhi
  simp only [hex, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  set v' := Classical.choose hex
  have hclose := cqloc_close_of_floor_eq q.beta_pos (Jt * W - 1) h1
  exact q.cqloc_negTerm_eq (Jt * W - 1) W hclose (q.cqloc_mirWord_digits h2) htail

end CQuadData

end GelfondSarnak.PisotNumeration
