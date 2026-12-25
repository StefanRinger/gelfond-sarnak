import GelfondSarnak.LocalLaws.BlockStatements

/-!
# Transfer with the actual end of the word: the prescription expansion

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer`: "Divide each actual digit word
into `[2, W)`, the subsequent length-`W` pieces through `J_0 W` and the high word from that index
to the last one. This last word is not padded. Every score in (cllt:blockdef) lies inside one
piece or straddles precisely one cut, as all pieces have length at least `m`. Prescribe the
first and last `m` letters of each piece and expand in their indicators. [...] Each summand is a
product of internal phase factors times endpoint indicators and a constant phase from the
crossing blocks."

This is a pure identity on digit words, for arbitrary cuts. The pieces are
`[c_k, c_{k+1})`, `k = 0, …, n`, with `c_0 = 2`, all of length at least `m`; the last piece is the
high word, ending at the actual end `c_{n+1} = ℓ(y) + 1`.

* `blkInner m F δ lo hi`: the windows inside `[lo, hi)`, `∑_{lo ≤ i ≤ hi − m} F(δ_i, …, δ_{i+m−1})`;
* `blkCross m F δ c`: the windows crossing the cut `c` (starts `c − m < i < c`);
* `blkHead`, `blkTail`: the first and the last `m` letters of a piece;
* `blkCrossOf m F u u'`: the crossing windows of the word `u u'` (last `m` letters of the left
  piece, first `m` letters of the right piece);
* `blkPiece m F θ δ lo hi u u'`: the piece factor `e(θ · inner) · 1[head = u, tail = u']`;
* `blk_window_split`: the window sum is the sum of the inner and the crossing windows;
* `blk_cross_eq`: the crossing windows depend only on the letters next to the cut;
* **`blk_presc_expand`**: `e(θ ∑_{2 ≤ i ≤ c_{n+1} − m} F(…)) = ∑_p (∏_k blkPiece(p_k)) ·
  e(θ ∑_{k<n} blkCrossOf(tail of p_k, head of p_{k+1}))` over all prescriptions
  `p : Fin (n+1) → (Fin m → Fin 2) × (Fin m → Fin 2)`, for every `0/1` word `δ`. For the score
  `f(y)` of (cllt:blockdef) take `δ_i = fibDigit i y` and `c_{n+1} = ℓ(y) + 1`.

Legality of the word is not used (illegal prescriptions simply have zero indicator).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.PisotNumeration

/-! ### Definitions -/

/-- The windows inside `[lo, hi)`: `∑_{lo ≤ i ≤ hi − m} F(δ_i, …, δ_{i+m−1})`. -/
def blkInner (m : ℕ) (F : (Fin m → ℕ) → ℤ) (δ : ℕ → ℕ) (lo hi : ℕ) : ℤ :=
  ∑ i ∈ Icc lo (hi - m), F (fun t => δ (i + t))

/-- The windows crossing the cut `c`: the starts `c − m < i < c`. -/
def blkCross (m : ℕ) (F : (Fin m → ℕ) → ℤ) (δ : ℕ → ℕ) (c : ℕ) : ℤ :=
  ∑ i ∈ Ico (c + 1 - m) c, F (fun t => δ (i + t))

/-- The first `m` letters `δ_{lo} ⋯ δ_{lo+m−1}` of a piece. -/
def blkHead (m : ℕ) (δ : ℕ → ℕ) (lo : ℕ) : Fin m → ℕ := fun t => δ (lo + t)

/-- The last `m` letters `δ_{hi−m} ⋯ δ_{hi−1}` of a piece. -/
def blkTail (m : ℕ) (δ : ℕ → ℕ) (hi : ℕ) : Fin m → ℕ := fun t => δ (hi - m + t)

/-- The word `u u'` of length `2m` (zero beyond). -/
def blkCat {m : ℕ} (u u' : Fin m → ℕ) (s : ℕ) : ℕ :=
  if h : s < m then u ⟨s, h⟩ else if h' : s - m < m then u' ⟨s - m, h'⟩ else 0

/-- The crossing windows of `u u'`: the windows of `u u'` starting at the offsets
`1, …, m − 1`. -/
def blkCrossOf (m : ℕ) (F : (Fin m → ℕ) → ℤ) (u u' : Fin m → ℕ) : ℤ :=
  ∑ j ∈ Ico 1 m, F (fun t => blkCat u u' (j + t))

/-- The piece factor `e(θ · (inner windows of [lo, hi))) · 1[head = u, tail = u']`. -/
def blkPiece (m : ℕ) (F : (Fin m → ℕ) → ℤ) (θ : ℝ) (δ : ℕ → ℕ) (lo hi : ℕ)
    (u u' : Fin m → ℕ) : ℂ :=
  eR (θ * (blkInner m F δ lo hi : ℝ)) *
    (if blkHead m δ lo = u ∧ blkTail m δ hi = u' then 1 else 0)

/-- A letter as an element of `Fin 2` (`min x 1`). -/
def blkBit (x : ℕ) : Fin 2 := ⟨min x 1, by omega⟩

/-! ### The window decomposition -/

lemma blk_Icc_eq_Ico (a b : ℕ) : Icc a b = Ico a (b + 1) := by
  ext i; simp only [mem_Icc, mem_Ico]; omega

/-- Paper: "Every score lies inside one piece or straddles precisely one cut, as all pieces
have length at least `m`": the window sum on `[2, c_{n+1})` is the sum of the inner windows of
the pieces and the crossing windows of the cuts `c_1, …, c_n`. -/
theorem blk_window_split (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (δ : ℕ → ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 2) :
    ∀ n : ℕ, (∀ k ≤ n, c k + m ≤ c (k + 1)) →
      ∑ i ∈ Icc 2 (c (n + 1) - m), F (fun t => δ (i + t)) =
        ∑ k ∈ range (n + 1), blkInner m F δ (c k) (c (k + 1)) +
          ∑ k ∈ range n, blkCross m F δ (c (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [blkInner, hc0]
  | succ n ih =>
    intro hc
    have hc' : ∀ k ≤ n, c k + m ≤ c (k + 1) := fun k hk => hc k (by omega)
    have hmono : ∀ k ≤ n + 1, 2 + k * m ≤ c k := by
      intro k hk
      induction k with
      | zero => simp [hc0]
      | succ k ihk =>
        have h3 := hc k (by omega)
        have h4 := ihk (by omega)
        rw [Nat.succ_mul]
        omega
    have h1 := hmono (n + 1) le_rfl
    have h2 := hc (n + 1) le_rfl
    have hm2 : 2 + m ≤ c (n + 1) := by
      have : m ≤ (n + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    have hm1 : m ≤ c (n + 1) := by omega
    have hA : 2 ≤ c (n + 1) + 1 - m := by omega
    have hC : c (n + 1) + 1 - m ≤ c (n + 1) := by omega
    have hD : c (n + 1) ≤ c (n + 1 + 1) + 1 - m := by omega
    have key : ∑ i ∈ Icc 2 (c (n + 1 + 1) - m), F (fun t => δ (i + t)) =
        ∑ i ∈ Icc 2 (c (n + 1) - m), F (fun t => δ (i + t)) +
          ∑ i ∈ Ico (c (n + 1) + 1 - m) (c (n + 1)), F (fun t => δ (i + t)) +
          ∑ i ∈ Icc (c (n + 1)) (c (n + 1 + 1) - m), F (fun t => δ (i + t)) := by
      rw [blk_Icc_eq_Ico, blk_Icc_eq_Ico, blk_Icc_eq_Ico,
        show c (n + 1 + 1) - m + 1 = c (n + 1 + 1) + 1 - m by omega,
        show c (n + 1) - m + 1 = c (n + 1) + 1 - m by omega,
        sum_Ico_consecutive _ hA hC, sum_Ico_consecutive _ (hA.trans hC) hD]
    rw [key, ih hc', sum_range_succ (fun k => blkInner m F δ (c k) (c (k + 1))) (n + 1),
      sum_range_succ (fun k => blkCross m F δ (c (k + 1))) n]
    unfold blkInner blkCross
    ring

/-- Paper: the crossing windows at a cut `c ≥ m` depend only on the last `m` letters before
the cut and the first `m` letters after it. -/
theorem blk_cross_eq (m : ℕ) (F : (Fin m → ℕ) → ℤ) (δ : ℕ → ℕ) {c : ℕ} (hc : m ≤ c) :
    blkCross m F δ c = blkCrossOf m F (blkTail m δ c) (blkHead m δ c) := by
  unfold blkCross blkCrossOf
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
    show c - (c + 1 - m) = m - 1 by omega]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  congr 1
  funext t
  have ht := t.2
  simp only [blkCat, blkTail, blkHead]
  split_ifs with h1 h2
  · congr 1; omega
  · congr 1; omega
  · exfalso; omega

/-! ### The prescription expansion -/

lemma blk_eR_add (a b : ℝ) : eR (a + b) = eR a * eR b := by
  unfold eR
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma blk_eR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eR (∑ i ∈ s, f i) = ∏ i ∈ s, eR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eR]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, blk_eR_add, ih]

lemma blk_bit_val {x : ℕ} (hx : x ≤ 1) : ((blkBit x : Fin 2) : ℕ) = x := by
  simp [blkBit]; omega

/-- A word of letters `≤ 1` equals the image of `u : Fin m → Fin 2` iff `u` is its bit word. -/
lemma blk_word_eq_iff {m : ℕ} {w : Fin m → ℕ} (hw : ∀ t, w t ≤ 1) (u : Fin m → Fin 2) :
    (w = fun t => (u t : ℕ)) ↔ u = fun t => blkBit (w t) := by
  constructor
  · rintro rfl
    funext t; apply Fin.ext; rw [blk_bit_val (hw t)]
  · rintro rfl
    funext t; rw [blk_bit_val (hw t)]

/-- Paper: Section `cllt:block-transfer`, "Prescribe the first and last `m` letters of each
piece and expand in their indicators. [...] Each summand is a product of internal phase factors
times endpoint indicators and a constant phase from the crossing blocks." For a `0/1` word `δ`
and cuts `c_0 = 2 < c_1 < ⋯ < c_{n+1}` with pieces of length at least `m`:
`e(θ ∑_{2 ≤ i ≤ c_{n+1} − m} F(δ_i, …, δ_{i+m−1})) =
∑_p (∏_{k ≤ n} blkPiece(c_k, c_{k+1}, p_k)) · e(θ ∑_{k < n} blkCrossOf(p_k.2, p_{k+1}.1))`. -/
theorem blk_presc_expand (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (θ : ℝ) (δ : ℕ → ℕ)
    (hδ : ∀ i, δ i ≤ 1) (n : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = 2)
    (hc : ∀ k ≤ n, c k + m ≤ c (k + 1)) :
    eR (θ * ((∑ i ∈ Icc 2 (c (n + 1) - m), F (fun t => δ (i + t)) : ℤ) : ℝ)) =
      ∑ p : Fin (n + 1) → (Fin m → Fin 2) × (Fin m → Fin 2),
        (∏ k : Fin (n + 1), blkPiece m F θ δ (c k) (c (k + 1))
            (fun t => ((p k).1 t : ℕ)) (fun t => ((p k).2 t : ℕ))) *
          eR (θ * ((∑ k : Fin n, blkCrossOf m F (fun t => ((p k.castSucc).2 t : ℕ))
            (fun t => ((p k.succ).1 t : ℕ)) : ℤ) : ℝ)) := by
  classical
  -- the actual prescription
  set pstar : Fin (n + 1) → (Fin m → Fin 2) × (Fin m → Fin 2) := fun k =>
    (fun t => blkBit (blkHead m δ (c k) t), fun t => blkBit (blkTail m δ (c (k + 1)) t))
    with hpstar
  have hhead : ∀ k, ∀ t, blkHead m δ k t ≤ 1 := fun k t => hδ _
  have htail : ∀ k, ∀ t, blkTail m δ k t ≤ 1 := fun k t => hδ _
  -- the product of the indicators
  have hind : ∀ p : Fin (n + 1) → (Fin m → Fin 2) × (Fin m → Fin 2),
      (∏ k : Fin (n + 1), blkPiece m F θ δ (c k) (c (k + 1))
          (fun t => ((p k).1 t : ℕ)) (fun t => ((p k).2 t : ℕ))) =
        if p = pstar then ∏ k : Fin (n + 1), eR (θ * (blkInner m F δ (c k) (c (k + 1)) : ℝ))
        else 0 := by
    intro p
    unfold blkPiece
    rw [prod_mul_distrib]
    split_ifs with hp
    · have h1 : (∏ k : Fin (n + 1), (if blkHead m δ (c k) = (fun t => ((p k).1 t : ℕ)) ∧
          blkTail m δ (c (k + 1)) = (fun t => ((p k).2 t : ℕ)) then (1 : ℂ) else 0)) = 1 := by
        refine prod_eq_one fun k _ => ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [blk_word_eq_iff (hhead _), hp],
          by rw [blk_word_eq_iff (htail _), hp]⟩)]
      rw [h1, mul_one]
    · obtain ⟨k, hk⟩ : ∃ k, p k ≠ pstar k := by
        by_contra h
        push Not at h
        exact hp (funext h)
      have h0 : (∏ k : Fin (n + 1), (if blkHead m δ (c k) = (fun t => ((p k).1 t : ℕ)) ∧
          blkTail m δ (c (k + 1)) = (fun t => ((p k).2 t : ℕ)) then (1 : ℂ) else 0)) = 0 := by
        refine prod_eq_zero (mem_univ k) (ite_eq_right_of_eq_false _ _ (eq_false ?_))
        rintro ⟨h1, h2⟩
        apply hk
        rw [blk_word_eq_iff (hhead _)] at h1
        rw [blk_word_eq_iff (htail _)] at h2
        exact Prod.ext h1 h2
      rw [h0, mul_zero]
  simp_rw [hind, ite_mul, zero_mul]
  rw [sum_ite_eq' univ pstar, ite_eq_left_of_eq_true _ _ (eq_true (mem_univ _))]
  -- the crossing blocks of the actual prescription
  have hcross : (∑ k : Fin n, blkCrossOf m F (fun t => ((pstar k.castSucc).2 t : ℕ))
      (fun t => ((pstar k.succ).1 t : ℕ))) = ∑ k ∈ range n, blkCross m F δ (c (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    have hmono : ∀ j ≤ n + 1, 2 + j * m ≤ c j := by
      intro j hj
      induction j with
      | zero => simp [hc0]
      | succ j ihj =>
        have h3 := hc j (by omega)
        have h4 := ihj (by omega)
        rw [Nat.succ_mul]
        omega
    have hk1 : m ≤ c (k + 1) := by
      have h5 := hmono (k + 1) (by omega)
      have : m ≤ (k + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    rw [blk_cross_eq m F δ hk1]
    congr 1
    · funext t
      simp only [hpstar, Fin.val_castSucc]
      exact blk_bit_val (htail _ t)
    · funext t
      simp only [hpstar, Fin.val_succ]
      exact blk_bit_val (hhead _ t)
  rw [hcross, blk_window_split m hm F δ c hc0 n hc]
  push_cast
  rw [mul_add, blk_eR_add, mul_sum, blk_eR_sum,
    ← Fin.prod_univ_eq_prod_range (fun k => eR (θ * (blkInner m F δ (c k) (c (k + 1)) : ℝ)))]

end GelfondSarnak.LocalLaws
