import GelfondSarnak.PisotNumeration.CQuadTileLattice

/-!
# Lemma `c:quadratic-finiteness`: legality, and the coding points of legal two-sided words

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness`, both norms.

* `legal_of_rem`: a word read off remainders in `[0, 1)` is legal, with remainders `< c` at
  restricted cuts ("choosing its largest digit `A` leaves a remainder in `[0, c)`");
* `legal_cap_step`: `f_l + cap_l ≤ β·cap_{l+1}` for legal words ("reading a finite permitted
  continuation backwards"), and `cQuadTileLegality_holds`: `CQuadTileLegalityStatement`;
* `code_bounds`: `(r_l, y_l)` lies in the narrow rectangle at restricted cuts and in the wide
  one at free cuts. All bounds come from one contraction argument (`tile_contract`): the
  violation at a cut is at most `|γ|` times the violation at a neighbouring cut.

Surjectivity and uniqueness of the coding are in `CQuadTileUnique.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-- A bounded quantity that is at most `θ < 1` times the positive part of its value at a
neighbouring index is `≤ 0`. -/
theorem tile_contract {ι : Type*} (u : ι → ℝ) (s : ι → ι) {θ K : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hK : ∀ i, u i ≤ K) (hu : ∀ i, u i ≤ θ * max 0 (u (s i))) (i : ι) : u i ≤ 0 := by
  have hn : ∀ n : ℕ, ∀ i, u i ≤ θ ^ n * max 0 K := by
    intro n
    induction n with
    | zero => intro i; rw [pow_zero, one_mul]; exact (hK i).trans (le_max_right _ _)
    | succ n ih =>
      intro i
      refine (hu i).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (max_le (by positivity) (ih _)) h0
  have ht : Filter.Tendsto (fun n : ℕ => θ ^ n * max 0 K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (max 0 K)
  exact ge_of_tendsto' ht fun n => hn n i

namespace CQuadData

variable {q : CQuadData}

/-! ### Greedy words are legal -/

theorem legal_le {f : ℤ → ℕ} (hf : q.Legal f) (l : ℤ) : f l ≤ q.digA := by
  rcases hf with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact h l

/-- Paper: c:quadratic-finiteness. A word read off a sequence of remainders in `[0, 1)` by
`βr_{l+1} = f_l + r_l` is legal, and its remainders at restricted cuts are `< c`. -/
theorem legal_of_rem {r : ℤ → ℝ} {f : ℤ → ℕ} (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l < 1)
    (hs : ∀ l, q.β * r (l + 1) = f l + r l) :
    q.Legal f ∧ ∀ l, q.Restricted f l → r l < q.capC := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  have hb := q.beta_pos
  have hle : ∀ l, f l ≤ q.digA := by
    intro l
    refine Nat.le_floor ?_
    have : q.β * r (l + 1) < q.β * 1 := mul_lt_mul_of_pos_left (h1 _) hb
    linarith [hs l, h0 l]
  -- the largest digit leaves a remainder below `c`
  have hcap : ∀ l, f l = q.digA → r l < q.capC := by
    intro l hl
    have : q.β * r (l + 1) < q.β * 1 := mul_lt_mul_of_pos_left (h1 _) hb
    have := hs l
    rw [hl] at this
    linarith
  have hR : ∀ l, q.Restricted f l → r l < q.capC := by
    rintro l (⟨-, h⟩ | ⟨hσ, j, hj1, hj2⟩)
    · exact hcap l h
    · obtain ⟨-, hbc⟩ := q.tile_pos hσ
      induction j generalizing l with
      | zero => exact hcap l (by simpa using hj2)
      | succ j ih =>
        have hr := ih (l + 1) (fun i hi => by
          have := hj1 (i + 1) (by omega)
          rwa [show l + ((i + 1 : ℕ) : ℤ) = l + 1 + i by push_cast; ring] at this)
          (by rwa [show l + ((j + 1 : ℕ) : ℤ) = l + 1 + j by push_cast; ring] at hj2)
        have h2 : (f l : ℝ) + 1 = q.digA := by
          have h3 := hj1 0 (by omega)
          rw [Nat.cast_zero, add_zero] at h3
          have h4 : 1 ≤ q.digA := by exact_mod_cast fA1
          rw [h3, Nat.cast_sub h4]; simp
        have : q.β * r (l + 1) < q.β * q.capC := mul_lt_mul_of_pos_left hr hb
        linarith [hs l]
  refine ⟨?_, hR⟩
  rcases q.hσ with h | h
  · refine Or.inr ⟨h, hle, fun p hp hrst => ?_⟩
    obtain ⟨-, hbc⟩ := q.tile_pos h
    have h2 := hR (p + 1) (Or.inr ⟨h, hrst⟩)
    have : q.β * r (p + 1) < q.β * q.capC := mul_lt_mul_of_pos_left h2 hb
    have h3 := hs p
    rw [hp] at h3
    linarith [h0 p]
  · refine Or.inl ⟨h, hle, fun l hl => ?_⟩
    obtain ⟨-, hbc⟩ := q.tile_neg h
    have h2 := hcap l hl
    have : q.β * r l < q.β * q.capC := mul_lt_mul_of_pos_left h2 hb
    have h3 := hs (l - 1)
    rw [sub_add_cancel] at h3
    have : (f (l - 1) : ℝ) < 1 := by linarith [h0 (l - 1)]
    have : f (l - 1) < 1 := by exact_mod_cast this
    omega

/-! ### The caps of legal words -/

variable (q)

open Classical in
/-- The cap of the remainder at the cut `l`: `c` at restricted cuts, `1` at free cuts. -/
def capAt (f : ℤ → ℕ) (l : ℤ) : ℝ := if q.Restricted f l then q.capC else 1

open Classical in
/-- The top of the stable coordinate at the cut `l`: `β` at restricted cuts, `β − 1` at free
cuts. -/
def topAt (f : ℤ → ℕ) (l : ℤ) : ℝ := if q.Restricted f l then q.β else q.β - 1

variable {q}

theorem capAt_res {f : ℤ → ℕ} {l : ℤ} (h : q.Restricted f l) : q.capAt f l = q.capC := by
  simp [capAt, h]

theorem capAt_free {f : ℤ → ℕ} {l : ℤ} (h : ¬ q.Restricted f l) : q.capAt f l = 1 := by
  simp [capAt, h]

theorem topAt_res {f : ℤ → ℕ} {l : ℤ} (h : q.Restricted f l) : q.topAt f l = q.β := by
  simp [topAt, h]

theorem topAt_free {f : ℤ → ℕ} {l : ℤ} (h : ¬ q.Restricted f l) : q.topAt f l = q.β - 1 := by
  simp [topAt, h]

theorem capAt_bounds (f : ℤ → ℕ) (l : ℤ) : 0 < q.capAt f l ∧ q.capAt f l ≤ 1 := by
  obtain ⟨fA, fc0, fc1, -⟩ := q.tile_facts
  by_cases h : q.Restricted f l
  · rw [capAt_res h]; exact ⟨fc0, fc1.le⟩
  · rw [capAt_free h]; exact ⟨one_pos, le_rfl⟩

theorem topAt_bounds (f : ℤ → ℕ) (l : ℤ) : q.β - 1 ≤ q.topAt f l ∧ q.topAt f l ≤ q.β := by
  by_cases h : q.Restricted f l
  · rw [topAt_res h]; constructor <;> linarith
  · rw [topAt_free h]; constructor <;> linarith

/-- The digit `A` makes the cut below it restricted. -/
theorem restricted_of_eq {f : ℤ → ℕ} {l : ℤ} (h : f l = q.digA) : q.Restricted f l := by
  rcases q.hσ with hσ | hσ
  · exact Or.inr ⟨hσ, 0, fun i hi => absurd hi (by omega), by simpa using h⟩
  · exact Or.inl ⟨hσ, h⟩

theorem restricted_pos (hσ : q.σ = 1) {f : ℤ → ℕ} {l : ℤ} :
    q.Restricted f l ↔ cqRst q.digA f l := by
  have hn : ¬ q.σ = -1 := by rw [hσ]; decide
  exact ⟨fun h => h.elim (fun h => absurd h.1 hn) (fun h => h.2), fun h => Or.inr ⟨hσ, h⟩⟩

theorem restricted_neg (hσ : q.σ = -1) {f : ℤ → ℕ} {l : ℤ} :
    q.Restricted f l ↔ f l = q.digA := by
  have hn : ¬ q.σ = 1 := by rw [hσ]; decide
  exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd h.1 hn), fun h => Or.inl ⟨hσ, h⟩⟩

/-- Positive norm: the digit `A − 1` keeps the type of the cut. -/
theorem restricted_step (hσ : q.σ = 1) {f : ℤ → ℕ} {l : ℤ} (h : f l + 1 = q.digA) :
    q.Restricted f l ↔ q.Restricted f (l + 1) := by
  rw [restricted_pos hσ, restricted_pos hσ]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    cases j with
    | zero => rw [Nat.cast_zero, add_zero] at hj2; omega
    | succ j =>
      refine ⟨j, fun i hi => ?_, ?_⟩
      · have := hj1 (i + 1) (by omega)
        rwa [show l + ((i + 1 : ℕ) : ℤ) = l + 1 + i by push_cast; ring] at this
      · rwa [show l + ((j + 1 : ℕ) : ℤ) = l + 1 + j by push_cast; ring] at hj2
  · rintro ⟨j, hj1, hj2⟩
    refine ⟨j + 1, fun i hi => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · subst hi0; rw [Nat.cast_zero, add_zero]; omega
      · have := hj1 (i - 1) (by omega)
        rwa [show l + 1 + ((i - 1 : ℕ) : ℤ) = l + i by
          rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
    · rwa [show l + ((j + 1 : ℕ) : ℤ) = l + 1 + j by push_cast; ring]

/-- In a legal word the digit `A` never stands below a restricted cut. -/
theorem legal_ne_of_restricted {f : ℤ → ℕ} (hf : q.Legal f) {l : ℤ}
    (h : q.Restricted f (l + 1)) : f l ≠ q.digA := by
  obtain ⟨fA, fc0, fc1, fA1, -⟩ := q.tile_facts
  have h4 : 1 ≤ q.digA := by exact_mod_cast fA1
  rcases hf with ⟨hσ, -, h2⟩ | ⟨hσ, -, h2⟩
  · have := h2 _ ((restricted_neg hσ).1 h)
    rw [add_sub_cancel_right] at this
    omega
  · exact fun h' => h2 l h' ((restricted_pos hσ).1 h)

/-- Paper: c:quadratic-finiteness ("For `σ = −1`, `βc = 1` resets that restricted cap after a
zero. For `σ = 1`, [...] `βc = (A − 1) + c`: the digit `A − 1` keeps the restricted cap, whereas
any smaller digit resets it"). For legal words `f_l + cap_l ≤ β·cap_{l+1}`. -/
theorem legal_cap_step {f : ℤ → ℕ} (hf : q.Legal f) (l : ℤ) :
    (f l : ℝ) + q.capAt f l ≤ q.β * q.capAt f (l + 1) := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  have hle := legal_le hf l
  have hcb := capAt_bounds (q := q) f l
  by_cases hR : q.Restricted f (l + 1)
  · have hne := legal_ne_of_restricted hf hR
    rw [capAt_res hR]
    rcases q.hσ with hσ | hσ
    · obtain ⟨-, hbc⟩ := q.tile_pos hσ
      by_cases hd : f l + 1 = q.digA
      · rw [capAt_res ((restricted_step hσ hd).2 hR), hbc]
        have : (f l : ℝ) + 1 = q.digA := by exact_mod_cast hd
        linarith
      · have : f l + 2 ≤ q.digA := by omega
        have : (f l : ℝ) + 2 ≤ q.digA := by exact_mod_cast this
        rw [hbc]; linarith
    · obtain ⟨-, hbc⟩ := q.tile_neg hσ
      have h0 : f l = 0 := by
        rcases hf with ⟨-, -, h2⟩ | ⟨hσ', -⟩
        · simpa using h2 _ ((restricted_neg hσ).1 hR)
        · rw [hσ] at hσ'; exact absurd hσ' (by decide)
      rw [h0, hbc]; push_cast; linarith
  · rw [capAt_free hR, mul_one]
    by_cases hd : f l = q.digA
    · rw [capAt_res (restricted_of_eq hd), hd]; exact fA.le
    · have : f l + 1 ≤ q.digA := by omega
      have : (f l : ℝ) + 1 ≤ q.digA := by exact_mod_cast this
      linarith

/-- Tails of legal words starting at `lo` are below the caps. -/
theorem legal_tails {f : ℤ → ℕ} (hf : q.Legal f) (lo : ℤ) (k : ℕ) :
    cqTail q.β f lo (lo + k) < q.capAt f (lo + k) := by
  have hb := q.beta_pos
  induction k with
  | zero => rw [Nat.cast_zero, add_zero, cqTail_lo]; exact (capAt_bounds f lo).1
  | succ k ih =>
    rw [show lo + ((k + 1 : ℕ) : ℤ) = lo + k + 1 by push_cast; ring]
    have hs := cqTail_succ hb f (show lo ≤ lo + (k : ℤ) by omega)
    have := legal_cap_step hf (lo + k)
    exact lt_of_mul_lt_mul_left (by linarith) hb.le

end CQuadData

/-- Paper: c:quadratic-finiteness ("A finite word, padded by zeros, is legal exactly when
[...]"), both norms. -/
theorem cQuadTileLegality_holds : CQuadTileLegalityStatement := by
  intro q
  have hβ := q.one_lt
  have h1 : ∀ x : ℝ, 0 ≤ x → q.Legal (cqDig q.β x) := fun x hx =>
    (CQuadData.legal_of_rem (r := cqRem q.β x) (fun l => (cqRem_mem hβ hx l).1)
      (fun l => (cqRem_mem hβ hx l).2) (fun l => cqRem_succ hβ hx l)).1
  refine ⟨h1, fun f hfin => ⟨?_, fun hf => ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact h1 x hx
  · obtain ⟨lo, hlo⟩ := hfin.bddBelow
    obtain ⟨hi, hhi⟩ := hfin.bddAbove
    set m := min lo 0 with hm
    set M := max (hi + 1) 0 with hM
    have hmM : m ≤ M := (min_le_right _ _).trans (le_max_right _ _)
    have hsupp : ∀ i, (i < m ∨ M ≤ i) → f i = 0 := by
      intro i hi'
      by_contra hne
      have a := hlo (Function.mem_support.2 hne)
      have b := hhi (Function.mem_support.2 hne)
      omega
    have htail : ∀ l, m ≤ l → l ≤ M → cqTail q.β f m l < 1 := by
      intro l hl _
      have := CQuadData.legal_tails hf m (l - m).toNat
      rw [show m + ((l - m).toNat : ℤ) = l by omega] at this
      exact this.trans_le (CQuadData.capAt_bounds f l).2
    refine ⟨cqTail q.β f m M * q.β ^ M, ?_, funext ?_⟩
    · have := q.beta_pos
      unfold cqTail; positivity
    · exact (cq_greedy_of_tails hβ f m M hmM (le_max_right _ _) hsupp rfl htail).1

namespace CQuadData

variable {q : CQuadData}

/-! ### The two series -/

theorem beta_inv_bounds : 0 < q.β⁻¹ ∧ q.β⁻¹ < 1 :=
  ⟨inv_pos.2 q.beta_pos, inv_lt_one_of_one_lt₀ q.one_lt⟩

theorem abs_gamma_lt : |q.γ| < 1 := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := q.tile_facts
  exact abs_lt.2 ⟨h1, h2⟩

theorem codeR_bound {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) (l : ℤ) (k : ℕ) :
    ‖(f (l - 1 - k) : ℝ) * (q.β⁻¹) ^ (k + 1)‖ ≤ q.digA * (q.β⁻¹) ^ (k + 1) := by
  have h1 := beta_inv_bounds (q := q)
  have h2 : (f (l - 1 - k) : ℝ) ≤ q.digA := by exact_mod_cast hf _
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_pos h1.1 _).le)]
  exact mul_le_mul_of_nonneg_right h2 (pow_pos h1.1 _).le

theorem codeY_bound {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) (l : ℤ) (k : ℕ) :
    ‖(f (l + k) : ℝ) * q.γ ^ k‖ ≤ q.digA * |q.γ| ^ k := by
  have h2 : (f (l + k) : ℝ) ≤ q.digA := by exact_mod_cast hf _
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem codeR_majorant : Summable fun k : ℕ => (q.digA : ℝ) * (q.β⁻¹) ^ (k + 1) := by
  have h1 := beta_inv_bounds (q := q)
  exact ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h1.1.le h1.2)).mul_left _

theorem codeY_majorant : Summable fun k : ℕ => (q.digA : ℝ) * |q.γ| ^ k :=
  (summable_geometric_of_lt_one (abs_nonneg _) abs_gamma_lt).mul_left _

theorem codeR_summable {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) (l : ℤ) :
    Summable fun k : ℕ => (f (l - 1 - k) : ℝ) * (q.β⁻¹) ^ (k + 1) :=
  codeR_majorant.of_norm_bounded (codeR_bound hf l)

theorem codeY_summable {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) (l : ℤ) :
    Summable fun k : ℕ => (f (l + k) : ℝ) * q.γ ^ k :=
  codeY_majorant.of_norm_bounded (codeY_bound hf l)

/-- The series are bounded uniformly in the cut. -/
theorem code_abs_le {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) :
    ∃ K : ℝ, ∀ l, |q.codeR f l| ≤ K ∧ |q.codeY f l| ≤ K := by
  refine ⟨max (∑' k : ℕ, (q.digA : ℝ) * (q.β⁻¹) ^ (k + 1)) (∑' k : ℕ, (q.digA : ℝ) * |q.γ| ^ k),
    fun l => ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩⟩
  · exact tsum_of_norm_bounded codeR_majorant.hasSum (codeR_bound hf l)
  · exact tsum_of_norm_bounded codeY_majorant.hasSum (codeY_bound hf l)

/-- `βr_{l+1} = f_l + r_l`. -/
theorem codeR_succ {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) (l : ℤ) :
    q.β * q.codeR f (l + 1) = f l + q.codeR f l := by
  have hb := q.beta_pos.ne'
  unfold codeR
  rw [(codeR_summable hf (l + 1)).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · rw [Nat.cast_zero, sub_zero, add_sub_cancel_right, zero_add, pow_one]; field_simp
  · refine tsum_congr fun k => ?_
    rw [show l + 1 - 1 - ((k + 1 : ℕ) : ℤ) = l - 1 - k by push_cast; ring, pow_succ (q.β⁻¹) (k + 1)]
    field_simp

/-- `y_l = f_l + γy_{l+1}`. -/
theorem codeY_succ {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) (l : ℤ) :
    q.codeY f l = f l + q.γ * q.codeY f (l + 1) := by
  unfold codeY
  rw [(codeY_summable hf l).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun k => ?_
    rw [show l + ((k + 1 : ℕ) : ℤ) = l + 1 + k by push_cast; ring, pow_succ]; ring

theorem codeR_nonneg (f : ℤ → ℕ) (l : ℤ) : 0 ≤ q.codeR f l :=
  tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (pow_pos beta_inv_bounds.1 _).le

/-- Bounded solutions of the two recursions are the values of the series. -/
theorem code_eq_of_rec {f : ℤ → ℕ} (hf : ∀ l, f l ≤ q.digA) {r y : ℤ → ℝ} {K : ℝ}
    (hr : ∀ l, |r l| ≤ K) (hy : ∀ l, |y l| ≤ K) (hrs : ∀ l, q.β * r (l + 1) = f l + r l)
    (hys : ∀ l, y l = f l + q.γ * y (l + 1)) (l : ℤ) :
    q.codeR f l = r l ∧ q.codeY f l = y l := by
  obtain ⟨K', hK'⟩ := code_abs_le (q := q) hf
  have hb := q.beta_pos
  have h1 := beta_inv_bounds (q := q)
  constructor
  · have := tile_contract (fun l => |q.codeR f l - r l|) (fun l => l - 1) (K := K' + K) h1.1.le h1.2
      (fun l => (abs_sub _ _).trans (add_le_add (hK' l).1 (hr l))) (fun l => ?_) l
    · exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    · rw [max_eq_right (abs_nonneg _)]
      have e1 := codeR_succ hf (l - 1)
      have e2 := hrs (l - 1)
      rw [sub_add_cancel] at e1 e2
      have e : q.codeR f l - r l = q.β⁻¹ * (q.codeR f (l - 1) - r (l - 1)) := by
        rw [eq_inv_mul_iff_mul_eq₀ hb.ne']; linarith
      rw [e, abs_mul, abs_of_pos h1.1]
  · have := tile_contract (fun l => |q.codeY f l - y l|) (fun l => l + 1) (K := K' + K)
      (abs_nonneg q.γ) abs_gamma_lt
      (fun l => (abs_sub _ _).trans (add_le_add (hK' l).2 (hy l))) (fun l => ?_) l
    · exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    · rw [max_eq_right (abs_nonneg _), ← abs_mul]
      refine le_of_eq (congrArg _ ?_)
      rw [codeY_succ hf l, hys l]; ring

/-! ### The rectangles contain the coding points -/

/-- Paper: c:quadratic-finiteness ("The two cap lengths are `1, c`"): `r_l ≤ cap_l`. -/
theorem codeR_le_cap {f : ℤ → ℕ} (hf : q.Legal f) (l : ℤ) : q.codeR f l ≤ q.capAt f l := by
  obtain ⟨K, hK⟩ := code_abs_le (legal_le hf)
  have hb := q.beta_pos
  have h1 := beta_inv_bounds (q := q)
  have := tile_contract (fun l => q.codeR f l - q.capAt f l) (fun l => l - 1) (K := K) h1.1.le h1.2
    (fun l => by linarith [(abs_le.1 (hK l).1).2, (capAt_bounds (q := q) f l).1]) (fun l => ?_) l
  · linarith
  · have e1 := codeR_succ (legal_le hf) (l - 1)
    have e2 := legal_cap_step hf (l - 1)
    rw [sub_add_cancel] at e1 e2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) h1.1.le)
    rw [le_inv_mul_iff₀ hb]; linarith

/-- Paper: c:quadratic-finiteness ("the even and odd geometric series bound `y_l` between `−1`
and `β`. If `e_l < A`, the upper bound improves by one"; for positive norm "`0 ≤ y_l ≤ β`" and the
comparison with the constant `A − 1` string): `lo ≤ y_l ≤ top_l`. -/
theorem codeY_bounds {f : ℤ → ℕ} (hf : q.Legal f) (l : ℤ) :
    q.lowY ≤ q.codeY f l ∧ q.codeY f l ≤ q.topAt f l := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  obtain ⟨K, hK⟩ := code_abs_le (legal_le hf)
  have hb := q.one_lt
  have hrec := codeY_succ (legal_le hf)
  rcases q.hσ with hσ | hσ
  · obtain ⟨hg, hbc⟩ := q.tile_pos hσ
    have hg0 : 0 < q.γ := by linarith
    refine ⟨?_, ?_⟩
    · rw [q.tile_lowY_pos hσ]
      exact tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (pow_pos hg0 _).le
    have := tile_contract (fun l => q.codeY f l - q.topAt f l) (fun l => l + 1) (K := K) hg0.le fg1
      (fun l => by linarith [(abs_le.1 (hK l).2).2, (topAt_bounds (q := q) f l).1]) (fun l => ?_) l
    · linarith
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) hg0.le)
      have key : (f l : ℝ) + q.γ * q.topAt f (l + 1) ≤ q.topAt f l := by
        have hgb : q.γ * q.β = 1 := by
          have := q.mul_eq; rw [hσ] at this; push_cast at this; linarith
        have hle := legal_le hf l
        by_cases hR : q.Restricted f (l + 1)
        · have hne := legal_ne_of_restricted hf hR
          rw [topAt_res hR, hgb]
          by_cases hd : f l + 1 = q.digA
          · rw [topAt_res ((restricted_step hσ hd).2 hR)]
            have : (f l : ℝ) + 1 = q.digA := by exact_mod_cast hd
            linarith
          · have : f l + 2 ≤ q.digA := by omega
            have : (f l : ℝ) + 2 ≤ q.digA := by exact_mod_cast this
            linarith [(topAt_bounds (q := q) f l).1]
        · rw [topAt_free hR, mul_sub, hgb]
          by_cases hd : f l = q.digA
          · rw [topAt_res (restricted_of_eq hd), hd]; linarith
          · have : f l + 1 ≤ q.digA := by omega
            have : (f l : ℝ) + 1 ≤ q.digA := by exact_mod_cast this
            linarith [(topAt_bounds (q := q) f l).1]
      rw [hrec l]; linarith
  · obtain ⟨hg, hbc⟩ := q.tile_neg hσ
    have hlo := q.tile_lowY_neg hσ
    have htop : ∀ l, (f l : ℝ) + q.capC ≤ q.topAt f l := by
      intro l
      have hle := legal_le hf l
      by_cases hd : f l = q.digA
      · rw [topAt_res (restricted_of_eq hd), hd]; exact fA.le
      · have : f l + 1 ≤ q.digA := by omega
        have : (f l : ℝ) + 1 ≤ q.digA := by exact_mod_cast this
        linarith [(topAt_bounds (q := q) f l).1]
    have := tile_contract (fun l => max (-1 - q.codeY f l) (q.codeY f l - q.topAt f l))
      (fun l => l + 1) (K := K) fc0.le fc1
      (fun l => max_le (by linarith [(abs_le.1 (hK l).2).1])
        (by linarith [(abs_le.1 (hK l).2).2, (topAt_bounds (q := q) f l).1])) (fun l => ?_) l
    · rw [hlo]
      exact ⟨by linarith [(max_le_iff.1 this).1], by linarith [(max_le_iff.1 this).2]⟩
    · set d := max 0 (max (-1 - q.codeY f (l + 1)) (q.codeY f (l + 1) - q.topAt f (l + 1))) with hd
      have d1 : -1 - q.codeY f (l + 1) ≤ d := (le_max_left _ _).trans (le_max_right _ _)
      have d2 : q.codeY f (l + 1) - q.topAt f (l + 1) ≤ d := (le_max_right _ _).trans (le_max_right _ _)
      have t2 := (topAt_bounds (q := q) f (l + 1)).2
      have e := hrec l
      rw [hg] at e
      have hf0 : (0 : ℝ) ≤ f l := Nat.cast_nonneg _
      refine max_le ?_ ?_
      · have : q.capC * q.codeY f (l + 1) ≤ q.capC * (q.β + d) :=
          mul_le_mul_of_nonneg_left (by linarith) fc0.le
        rw [e]; nlinarith
      · have : q.capC * (-1 - d) ≤ q.capC * q.codeY f (l + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) fc0.le
        rw [e]; nlinarith [htop l]

/-- Paper: c:quadratic-finiteness ("If `e_l = A`, then `e_{l+1} ≤ A − 1`, and the lower bound
improves [...] to `β − 1`"; for positive norm "If that difference is the digit `A`, the cut is in
the restricted cap"): `y_l ≥ β − 1` at restricted cuts. -/
theorem codeY_restricted {f : ℤ → ℕ} (hf : q.Legal f) {l : ℤ} (hR : q.Restricted f l) :
    q.β - 1 ≤ q.codeY f l := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  have hrec := codeY_succ (legal_le hf)
  rcases hR with ⟨hσ, h⟩ | ⟨hσ, j, hj1, hj2⟩
  · obtain ⟨hg, hbc⟩ := q.tile_neg hσ
    have hfree : ¬ q.Restricted f (l + 1) := fun h' => legal_ne_of_restricted hf h' h
    have h1 := (codeY_bounds hf (l + 1)).2
    rw [topAt_free hfree] at h1
    have : q.capC * q.codeY f (l + 1) ≤ q.capC * (q.β - 1) := mul_le_mul_of_nonneg_left h1 fc0.le
    rw [hrec l, h, hg]; nlinarith
  · obtain ⟨hg, hbc⟩ := q.tile_pos hσ
    have hg0 : 0 < q.γ := by linarith
    have hgb : q.γ * q.β = 1 := by
      have := q.mul_eq; rw [hσ] at this; push_cast at this; linarith
    induction j generalizing l with
    | zero =>
      have h0 := (codeY_bounds hf (l + 1)).1
      rw [q.tile_lowY_pos hσ] at h0
      rw [Nat.cast_zero, add_zero] at hj2
      rw [hrec l, hj2]; nlinarith
    | succ j ih =>
      have h1 := ih (l := l + 1) (fun i hi => by
        have := hj1 (i + 1) (by omega)
        rwa [show l + ((i + 1 : ℕ) : ℤ) = l + 1 + i by push_cast; ring] at this)
        (by rwa [show l + ((j + 1 : ℕ) : ℤ) = l + 1 + j by push_cast; ring] at hj2)
      have h2 : (f l : ℝ) + 1 = q.digA := by
        have h3 := hj1 0 (by omega)
        rw [Nat.cast_zero, add_zero] at h3
        have h4 : 1 ≤ q.digA := by exact_mod_cast fA1
        rw [h3, Nat.cast_sub h4]; simp
      have : q.γ * (q.β - 1) ≤ q.γ * q.codeY f (l + 1) := mul_le_mul_of_nonneg_left h1 hg0.le
      rw [hrec l]; nlinarith

/-- Paper: c:quadratic-finiteness ("This proves inclusion in the two displayed rectangles"). -/
theorem code_bounds {f : ℤ → ℕ} (hf : q.Legal f) (l : ℤ) :
    q.codeP f l ∈ q.Tile ∧ (q.Restricted f l → q.codeP f l ∈ q.narrowRect) ∧
      (¬ q.Restricted f l → q.codeP f l ∈ q.wideRect) := by
  have h1 := codeR_nonneg (q := q) f l
  have h2 := codeR_le_cap hf l
  obtain ⟨h3, h4⟩ := codeY_bounds hf l
  have hn : q.Restricted f l → q.codeP f l ∈ q.narrowRect := by
    intro hR
    rw [capAt_res hR] at h2
    rw [topAt_res hR] at h4
    exact ⟨⟨h1, h2⟩, codeY_restricted hf hR, h4⟩
  have hw : ¬ q.Restricted f l → q.codeP f l ∈ q.wideRect := by
    intro hR
    rw [capAt_free hR] at h2
    rw [topAt_free hR] at h4
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨?_, hn, hw⟩
  by_cases hR : q.Restricted f l
  · exact Or.inr (hn hR)
  · exact Or.inl (hw hR)

end CQuadData

end GelfondSarnak.PisotNumeration
