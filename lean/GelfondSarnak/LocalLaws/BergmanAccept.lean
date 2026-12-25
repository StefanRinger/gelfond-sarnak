import GelfondSarnak.LocalLaws.BergmanSync
import GelfondSarnak.LocalLaws.BergmanDigits

/-!
# The transducer reads the Bergman expansion (Section `cllt:bgtrans`)

Paper, `pisot-laws.tex`, Section `cllt:bgtrans`: "Read triples `(z_i, p_i, r_i)` at indices
`H, H−1, …, 1`, `H` even, and finish with the central digit `d₀`. [...] the left side is `√5`
times the difference of the two represented numbers by Binet's formula. [...] Here are finite
bounds on all accepting paths. [...] A valid unpadded input then has exactly one output."

Structure of the proof:
* the run invariant: after reading positions `k, …, 1` from a state, the carries are
  `x^k X₀ + ∑ ((2x − 1)p_i − z_i)x^{i−1}` at both roots `x = φ, ψ` of `x² = x + 1`;
* the terminal condition is `φX − (φY)' + √5d₀ = 0`, i.e. by Binet's formula the output
  expansion represents the input integer;
* uniqueness: an accepting output is a legal finite expansion of `n`, hence the Bergman
  expansion (`bergmanExpansion_holds`);
* existence: on the Bergman digits both embeddings of both carries are below `9` in absolute
  value at every cut (`X'` and `Y'` by the geometric series, `X` and `Y` by the cancellation
  `√5 n = ∑ z_j(φ^j − ψ^j)` against the Bergman identity and its conjugate), which gives the
  retained carry box `bgCarryBound` (`bg_box`).

Main result: `bgTransAccept_holds : BgTransAcceptStatement`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

open Real

/-! ## Words read from position `H` down -/

/-- The word `f(H) f(H−1) ⋯ f(1)`. -/
def bgWordOf (f : ℕ → Bool) (H : ℕ) : List Bool := (List.range H).map fun j => f (H - j)

theorem bgWordOf_succ (f : ℕ → Bool) (H : ℕ) : bgWordOf f (H + 1) = f (H + 1) :: bgWordOf f H := by
  unfold bgWordOf
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp, List.mem_range] at hj ⊢
  congr 1
  omega

theorem bgWordOf_length (f : ℕ → Bool) (H : ℕ) : (bgWordOf f H).length = H := by
  simp [bgWordOf]

/-- The triples at positions `k, k − 1, …, 1`. -/
def bgTr (Z P R : ℕ → Bool) : ℕ → List (Bool × Bool × Bool)
  | 0 => []
  | k + 1 => (Z (k + 1), P (k + 1), R (k + 1)) :: bgTr Z P R k

theorem bgTriples_wordOf (Z P R : ℕ → Bool) (H : ℕ) :
    bgTriples (bgWordOf Z H) (bgWordOf P H) (bgWordOf R H) = bgTr Z P R H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    simp only [bgTriples] at ih ⊢
    rw [bgWordOf_succ, bgWordOf_succ, bgWordOf_succ, List.zip_cons_cons, List.zip_cons_cons, ih]
    rfl

/-- A list of length `H` is read off by position. -/
theorem bgWordOf_list (l : List Bool) : bgWordOf (fun i => l.getD (l.length - i) false) l.length = l := by
  apply List.ext_getElem (bgWordOf_length _ _)
  intro j h1 h2
  simp only [bgWordOf, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

/-! ## The run invariant -/

/-- The value `a + bx` of a carry pair. -/
def bgV (x : ℝ) (a b : ℤ) : ℝ := a + b * x

/-- The signed negative digit `e = (−1)^i r` at position `i`. -/
def bgSgn (i : ℕ) (r : Bool) : ℤ := if Odd i then -bgBit r else bgBit r

theorem bgStep_spec {s m : BgState} {z p r : Bool} (h : bgStep s z p r = some m) :
    (s.i0 && z || s.j0 && p || s.k0 && r) = false ∧ bgCarryBound m.a m.b = true ∧
      bgCarryBound m.c m.d = true ∧
      m = ⟨!s.t, z, p, r, s.b - bgBit p - bgBit z, s.a + s.b + 2 * bgBit p,
        s.d - (if s.t then -bgBit r else bgBit r) - bgBit z,
        s.c + s.d + 2 * (if s.t then -bgBit r else bgBit r)⟩ := by
  unfold bgStep at h
  by_cases h1 : (s.i0 && z || s.j0 && p || s.k0 && r) = true
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨h2, h3⟩ := h
  simp only [Option.some.injEq] at h3
  subst h3
  simp only [Bool.and_eq_true] at h2
  exact ⟨by simpa using h1, h2.1, h2.2, rfl⟩

theorem bgStep_of_spec (s : BgState) (z p r : Bool)
    (h1 : (s.i0 && z || s.j0 && p || s.k0 && r) = false)
    (h2 : bgCarryBound (s.b - bgBit p - bgBit z) (s.a + s.b + 2 * bgBit p) = true)
    (h3 : bgCarryBound (s.d - (if s.t then -bgBit r else bgBit r) - bgBit z)
      (s.c + s.d + 2 * (if s.t then -bgBit r else bgBit r)) = true) :
    bgStep s z p r = some ⟨!s.t, z, p, r, s.b - bgBit p - bgBit z, s.a + s.b + 2 * bgBit p,
        s.d - (if s.t then -bgBit r else bgBit r) - bgBit z,
        s.c + s.d + 2 * (if s.t then -bgBit r else bgBit r)⟩ := by
  simp only [bgStep, h1, Bool.false_eq_true, if_false, h2, h3, Bool.and_self, if_true]

theorem bgV_step (x : ℝ) (hx : x ^ 2 = x + 1) (a b : ℤ) (p z : ℤ) :
    bgV x (b - p - z) (a + b + 2 * p) = x * bgV x a b + ((2 * x - 1) * p - z) := by
  unfold bgV; push_cast; linear_combination (-(b : ℝ)) * hx

/-- The run invariant on `bgTr` of the functions shifted by `m` (positions `m + k, …, m + 1`). -/
theorem bg_run_inv (x : ℝ) (hx : x ^ 2 = x + 1) (Z P R : ℕ → Bool) (m : ℕ) :
    ∀ (k : ℕ) (s s' : BgState),
      bgRun s (bgTr (fun i => Z (m + i)) (fun i => P (m + i)) (fun i => R (m + i)) k) = some s' →
      s.t = decide (Odd (m + k)) →
      bgV x s'.a s'.b = x ^ k * bgV x s.a s.b +
          ∑ i ∈ Finset.range k, ((2 * x - 1) * bgBit (P (m + i + 1)) - bgBit (Z (m + i + 1))) * x ^ i ∧
        bgV x s'.c s'.d = x ^ k * bgV x s.c s.d +
          ∑ i ∈ Finset.range k,
            ((2 * x - 1) * bgSgn (m + i + 1) (R (m + i + 1)) - bgBit (Z (m + i + 1))) * x ^ i ∧
        s'.t = decide (Odd m) := by
  intro k
  induction k with
  | zero =>
    intro s s' h ht
    simp only [bgTr, bgRun, Option.some.injEq] at h
    subst h
    simp [ht]
  | succ k ih =>
    intro s s' h ht
    simp only [bgTr] at h
    rw [bgRun_cons] at h
    cases hst : bgStep s (Z (m + (k + 1))) (P (m + (k + 1))) (R (m + (k + 1))) with
    | none => rw [hst] at h; simp at h
    | some m' =>
      rw [hst, Option.bind_some] at h
      obtain ⟨-, -, -, hm⟩ := bgStep_spec hst
      have hmt : m'.t = decide (Odd (m + k)) := by
        rw [hm]; simp only; rw [ht, ← add_assoc]
        by_cases hk : Odd (m + k) <;> simp [hk, Nat.odd_add_one]
      obtain ⟨h1, h2, h3⟩ := ih m' s' h hmt
      have hsg : (if s.t then -bgBit (R (m + (k + 1))) else bgBit (R (m + (k + 1)))) =
          bgSgn (m + k + 1) (R (m + k + 1)) := by
        rw [ht, bgSgn, ← add_assoc]; simp
      rw [hsg, ← add_assoc] at hm
      refine ⟨?_, ?_, h3⟩
      · rw [h1, hm, bgV_step x hx, Finset.sum_range_succ]; ring
      · rw [h2, hm]
        simp only
        rw [bgV_step x hx, Finset.sum_range_succ]; ring

/-- Splitting off the lowest position. -/
theorem bgTr_shift_succ (Z P R : ℕ → Bool) (m : ℕ) : ∀ j : ℕ,
    bgTr (fun i => Z (m + i)) (fun i => P (m + i)) (fun i => R (m + i)) (j + 1) =
      bgTr (fun i => Z (m + 1 + i)) (fun i => P (m + 1 + i)) (fun i => R (m + 1 + i)) j ++
        [(Z (m + 1), P (m + 1), R (m + 1))] := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [bgTr, ih, bgTr]
    simp only [List.cons_append, List.cons.injEq, and_true]
    rw [show m + 1 + (j + 1) = m + (j + 1 + 1) by omega]

/-- Legality along a run. -/
theorem bg_run_legal (Z P R : ℕ → Bool) (m : ℕ) : ∀ (k : ℕ) (s s' : BgState),
    bgRun s (bgTr (fun i => Z (m + i)) (fun i => P (m + i)) (fun i => R (m + i)) k) = some s' →
    (∀ i, 1 ≤ i → i < k → (Z (m + i + 1) && Z (m + i)) = false ∧
        (P (m + i + 1) && P (m + i)) = false ∧ (R (m + i + 1) && R (m + i)) = false) ∧
      (1 ≤ k → (s.i0 && Z (m + k)) = false ∧ (s.j0 && P (m + k)) = false ∧
        (s.k0 && R (m + k)) = false) ∧
      (1 ≤ k → s'.i0 = Z (m + 1) ∧ s'.j0 = P (m + 1) ∧ s'.k0 = R (m + 1)) ∧
      (k = 0 → s' = s) := by
  intro k
  induction k with
  | zero =>
    intro s s' h
    simp only [bgTr, bgRun, Option.some.injEq] at h
    subst h
    refine ⟨fun i h1 h2 => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
  | succ k ih =>
    intro s s' h
    simp only [bgTr] at h
    rw [bgRun_cons] at h
    cases hst : bgStep s (Z (m + (k + 1))) (P (m + (k + 1))) (R (m + (k + 1))) with
    | none => rw [hst] at h; simp at h
    | some m' =>
      rw [hst, Option.bind_some] at h
      obtain ⟨hc, -, -, hm⟩ := bgStep_spec hst
      obtain ⟨h1, h2, h3, h4⟩ := ih m' s' h
      simp only [Bool.or_eq_false_iff] at hc
      refine ⟨fun i hi1 hi2 => ?_, fun _ => ⟨hc.1.1, hc.1.2, hc.2⟩, fun _ => ?_, fun h => by omega⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with hi | rfl
        · exact h1 i hi1 hi
        · have := h2 hi1
          rw [hm] at this
          simp only at this
          rw [show m + (i + 1) = m + i + 1 by ring] at this
          exact this
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [h4 rfl, hm]; simp
        · exact h3 hk

/-! ## The terminal condition -/

theorem bg_terminal_spec {s : BgState} {d0 : Bool} (h : bgTerminal s d0 = true) :
    s.t = false ∧ s.i0 = false ∧ (d0 && s.j0) = false ∧ (d0 && s.k0) = false ∧
      s.b - s.c - 2 * s.d - bgBit d0 = 0 ∧ s.a + s.b + s.c + s.d + 2 * bgBit d0 = 0 := by
  unfold bgTerminal at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, by simpa using h3, by simpa using h4, h5, h6⟩

/-- `φX − (φY)' + √5d₀` in coordinates. -/
theorem bg_terminal_alg (a b c d e : ℤ) :
    goldenRatio * bgV goldenRatio a b - goldenConj * bgV goldenConj c d + √5 * e =
      ((b - c - 2 * d - e : ℤ) : ℝ) + ((a + b + c + d + 2 * e : ℤ) : ℝ) * goldenRatio := by
  have h1 : goldenConj = 1 - goldenRatio := one_sub_goldenConj.symm
  have h2 : √5 = 2 * goldenRatio - 1 := by unfold goldenRatio; ring
  unfold bgV
  rw [h1, h2]
  push_cast
  linear_combination ((b : ℝ) - d) * goldenRatio_sq

theorem bg_int_phi_zero {p q : ℤ} (h : (p : ℝ) + q * goldenRatio = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply goldenRatio_irrational
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    refine ⟨(-p / q : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hq']
    linarith

/-! ## Sums over positions -/

/-- A finitely supported sum over `ℤ` split at the centre. -/
theorem bg_finsum_split {M : Type} [AddCommMonoid M] (g : ℤ → M) (H : ℕ)
    (hg : ∀ i : ℤ, (H : ℤ) < |i| → g i = 0) :
    ∑ᶠ i : ℤ, g i = g 0 + ∑ k ∈ Finset.range H, g ((k : ℤ) + 1) +
      ∑ k ∈ Finset.range H, g (-((k : ℤ) + 1)) := by
  rw [bg_finsum_range g (-(H : ℤ)) (H + (H + 1)) (fun i hi => by
    have h1 : ¬ (H : ℤ) < |i| := fun h => hi (hg i h)
    rw [not_lt, abs_le] at h1
    constructor <;> push_cast <;> omega)]
  rw [Finset.sum_range_add, Finset.sum_range_succ']
  have h1 : ∑ x ∈ Finset.range H, g (-(H : ℤ) + x) = ∑ k ∈ Finset.range H, g (-((k : ℤ) + 1)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    congr 1
    rw [show ((H - 1 - k : ℕ) : ℤ) = (H : ℤ) - 1 - k by omega]
    ring
  rw [h1]
  simp only [Nat.cast_add, Nat.cast_one]
  have h2 : ∀ k : ℕ, -(H : ℤ) + ((H : ℤ) + ((k : ℤ) + 1)) = (k : ℤ) + 1 := fun k => by ring
  have h3 : -(H : ℤ) + ((H : ℤ) + ((0 : ℕ) : ℤ)) = 0 := by simp
  simp only [h2, h3]
  abel

/-- Pairwise relations of a list. -/
theorem bg_pairwise_mem {R : ℕ → ℕ → Prop} : ∀ {l : List ℕ}, l.Pairwise R → ∀ {x y : ℕ},
    x ∈ l → y ∈ l → x = y ∨ R x y ∨ R y x
  | [], _, _, _, hx, _ => by simp at hx
  | a :: l, h, x, y, hx, hy => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hy with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · subst h1; exact Or.inr (Or.inl (h.1 y h2))
    · subst h2; exact Or.inr (Or.inr (h.1 x h1))
    · exact bg_pairwise_mem h.2 h1 h2

instance bgZeckTrans : Trans (fun a b : ℕ => b + 2 ≤ a) (fun a b : ℕ => b + 2 ≤ a)
    (fun a b : ℕ => b + 2 ≤ a) := ⟨fun h1 h2 => by omega⟩

theorem bg_zeck_pw (n : ℕ) : ((Nat.zeckendorf n) ++ [0]).Pairwise (fun a b => b + 2 ≤ a) :=
  List.isChain_iff_pairwise.1 (Nat.isZeckendorfRep_zeckendorf n)

theorem bg_zeck_ge_two {n i : ℕ} (hi : i ∈ Nat.zeckendorf n) : 2 ≤ i := by
  have h := bg_zeck_pw n
  rw [List.pairwise_append] at h
  exact h.2.2 i hi 0 (by simp)

theorem bg_zeck_adj {n i : ℕ} (hi : i ∈ Nat.zeckendorf n) : i + 1 ∉ Nat.zeckendorf n := by
  intro h
  have hp := (List.pairwise_append.1 (bg_zeck_pw n)).1
  rcases bg_pairwise_mem hp hi h with h1 | h1 | h1
  all_goals (try simp only at h1)
  all_goals omega

theorem bg_zeck_nodup (n : ℕ) : (Nat.zeckendorf n).Nodup := by
  have hp := (List.pairwise_append.1 (bg_zeck_pw n)).1
  exact hp.imp fun h1 h2 => by omega

theorem bg_list_sum_range' (l : List ℕ) (hl : l.Nodup) (M : ℕ) (hM : ∀ i ∈ l, i < M) (f : ℕ → ℝ) :
    (l.map f).sum = ∑ i ∈ Finset.range M, if i ∈ l then f i else 0 := by
  rw [← Finset.sum_filter, ← List.sum_toFinset f hl]
  congr 1
  ext i
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨hM i h, h⟩, fun h => h.2⟩

/-- The Zeckendorf sum by positions `1, …, H`. -/
theorem bg_zeck_sum (n H : ℕ) (hH : ∀ i ∈ Nat.zeckendorf n, i ≤ H) :
    (n : ℝ) = ∑ k ∈ Finset.range H, (bgBit (bgZeck n (k + 1)) : ℝ) * (Nat.fib (k + 1) : ℝ) := by
  have h := Nat.sum_zeckendorf_fib n
  have h2 : (n : ℝ) = ((Nat.zeckendorf n).map fun i => (Nat.fib i : ℝ)).sum := by
    conv_lhs => rw [← h]
    push_cast [List.map_map]
    rfl
  rw [h2, bg_list_sum_range' _ (bg_zeck_nodup n) (H + 1) (fun i hi => by have := hH i hi; omega),
    Finset.sum_range_succ']
  simp only [bgZeck, bgBit]
  have h0 : (0 ∉ Nat.zeckendorf n) := fun h0 => by have := bg_zeck_ge_two h0; omega
  rw [if_neg h0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k + 1 ∈ Nat.zeckendorf n <;> simp [hk]

theorem bg_fib_le_pow : ∀ k : ℕ, (Nat.fib (k + 1) : ℝ) ≤ goldenRatio ^ k
  | 0 => by simp
  | 1 => by simp [Nat.fib_two]; exact one_lt_goldenRatio.le
  | k + 2 => by
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ, pow_succ, mul_assoc, ← sq, goldenRatio_sq]
    have h1 := bg_fib_le_pow k
    have h2 := bg_fib_le_pow (k + 1)
    rw [pow_succ] at h2
    nlinarith [pow_pos goldenRatio_pos k]

/-! ## The terminal value -/

theorem bg_sgn_conj (j : ℕ) (r : Bool) :
    (bgSgn j r : ℝ) * goldenConj ^ j = (bgBit r : ℝ) * (goldenRatio ^ j)⁻¹ := by
  have h : goldenConj = -goldenRatio⁻¹ := by rw [inv_goldenRatio]; ring
  rw [h, neg_pow, inv_pow]
  unfold bgSgn
  rcases Nat.even_or_odd j with he | ho
  · have : ¬ Odd j := Nat.not_odd_iff_even.2 he
    rw [if_neg this, he.neg_one_pow]; ring
  · rw [if_pos ho, ho.neg_one_pow]; push_cast; ring

theorem bg_term (p z r : Bool) (j : ℕ) :
    goldenRatio * (((2 * goldenRatio - 1) * bgBit p - bgBit z) * goldenRatio ^ j) -
      goldenConj * (((2 * goldenConj - 1) * bgSgn (j + 1) r - bgBit z) * goldenConj ^ j) =
    √5 * ((bgBit p : ℝ) * goldenRatio ^ (j + 1) + (bgBit r : ℝ) * (goldenRatio ^ (j + 1))⁻¹ -
      (bgBit z : ℝ) * (Nat.fib (j + 1) : ℝ)) := by
  have h1 := bg_sgn_conj (j + 1) r
  have h2 : √5 * (Nat.fib (j + 1) : ℝ) = goldenRatio ^ (j + 1) - goldenConj ^ (j + 1) := by
    rw [coe_fib_eq]; field_simp
  have h3 : 2 * goldenRatio - 1 = √5 := by unfold goldenRatio; ring
  have h4 : 2 * goldenConj - 1 = -√5 := by unfold goldenConj; ring
  rw [h3, h4]
  linear_combination √5 * h1 + (bgBit z : ℝ) * h2

/-- Paper: `cllt:bgtrans`, (cllt:terminal): "the left side is `√5` times the difference of
the two represented numbers by Binet's formula". -/
theorem bg_accept_value (Z P R : ℕ → Bool) (H : ℕ) (hH : Even H) (d0 : Bool) (s : BgState)
    (hrun : bgRun bgZero (bgTr Z P R H) = some s) (hterm : bgTerminal s d0 = true) :
    ∑ k ∈ Finset.range H, (bgBit (P (k + 1)) : ℝ) * goldenRatio ^ (k + 1) + (bgBit d0 : ℝ) +
        ∑ k ∈ Finset.range H, (bgBit (R (k + 1)) : ℝ) * (goldenRatio ^ (k + 1))⁻¹ =
      ∑ k ∈ Finset.range H, (bgBit (Z (k + 1)) : ℝ) * (Nat.fib (k + 1) : ℝ) := by
  have hrun' : bgRun bgZero (bgTr (fun i => Z (0 + i)) (fun i => P (0 + i)) (fun i => R (0 + i)) H)
      = some s := by simpa using hrun
  have ht : bgZero.t = decide (Odd (0 + H)) := by
    simp only [zero_add, bgZero]; rw [decide_eq_false (Nat.not_odd_iff_even.2 hH)]
  obtain ⟨hX, -, -⟩ := bg_run_inv goldenRatio goldenRatio_sq Z P R 0 H _ _ hrun' ht
  obtain ⟨-, hY, -⟩ := bg_run_inv goldenConj goldenConj_sq Z P R 0 H _ _ hrun' ht
  obtain ⟨-, -, -, -, h5, h6⟩ := bg_terminal_spec hterm
  have hT := bg_terminal_alg s.a s.b s.c s.d (bgBit d0)
  rw [h5, h6, hX, hY] at hT
  simp only [bgZero, bgV, Int.cast_zero, zero_mul, add_zero, mul_zero, zero_add] at hT
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib] at hT
  have hT' : √5 * ((∑ k ∈ Finset.range H, ((bgBit (P (k + 1)) : ℝ) * goldenRatio ^ (k + 1) +
      (bgBit (R (k + 1)) : ℝ) * (goldenRatio ^ (k + 1))⁻¹ -
      (bgBit (Z (k + 1)) : ℝ) * (Nat.fib (k + 1) : ℝ))) + bgBit d0) = 0 := by
    rw [mul_add, Finset.mul_sum]
    simp only [← bg_term]
    linarith
  have h5' : √5 ≠ 0 := by positivity
  have := (mul_eq_zero.1 hT').resolve_left h5'
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith

/-! ## Part (1): the expansion lives in `[−H, H]` -/

theorem bg_zeck_top (n H : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) :
    ∀ i ∈ Nat.zeckendorf n, i + 6 ≤ H := by
  intro i hi
  by_contra h
  have := hz i (by omega)
  simp [bgZeck, hi] at this

theorem bg_digit_zero_n : bgDigit 0 = fun _ => 0 := by
  have h := (bergmanExpansion_holds 0).2.2.2 (fun _ => 0)
    ⟨fun _ => by simp, fun _ h => by simp at h, by simp⟩ (by simp)
  exact h.symm

theorem bg_digits_high (n H : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) :
    ∀ i : ℤ, (H : ℤ) < |i| → bgDigit n i = 0 := by
  intro i hi
  have htop := bg_zeck_top n H hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [bg_digit_zero_n]
  have hne : Nat.zeckendorf n ≠ [] := by
    intro h; have := Nat.sum_zeckendorf_fib n; rw [h] at this; simp at this; omega
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  have ha : a + 6 ≤ H := htop a (by rw [hal]; simp)
  have hlt : n < Nat.fib (H - 5) := by
    have h1 := (Nat.isZeckendorfRep_zeckendorf n).sum_fib_lt (n := H - 5) (by
      intro b hb; rw [hal] at hb; simp at hb; omega)
    rwa [Nat.sum_zeckendorf_fib] at h1
  have hlt' : (n : ℝ) < goldenRatio ^ (H - 6) := by
    have h2 := bg_fib_le_pow (H - 6)
    rw [show H - 6 + 1 = H - 5 by omega] at h2
    exact lt_of_lt_of_le (by exact_mod_cast hlt) h2
  have htp : GelfondSarnak.Pisot.topPlace goldenRatio n ≤ H - 6 := Nat.sInf_le hlt'
  by_contra hd
  have hs := bg_digit_support n hd
  have hdep := bg_depth_le n
  rw [lt_abs] at hi
  omega

/-! ## Words and positions -/

theorem bgWordOf_congr {f g : ℕ → Bool} {H : ℕ} (h : ∀ i, 1 ≤ i → i ≤ H → f i = g i) :
    bgWordOf f H = bgWordOf g H := by
  unfold bgWordOf
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact h _ (by omega) (by omega)

theorem bgWordOf_count (f : ℕ → Bool) (H : ℕ) :
    (bgWordOf f H).count true = ∑ k ∈ Finset.range H, if f (k + 1) then 1 else 0 := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [bgWordOf_succ, List.count_cons, ih, Finset.sum_range_succ]
    cases f (H + 1) <;> simp

/-- A Boolean as a digit. -/
def bgBitN (x : Bool) : ℕ := if x then 1 else 0

theorem bg_bitN_cast (x : Bool) : ((bgBitN x : ℕ) : ℝ) = (bgBit x : ℝ) := by
  cases x <;> simp [bgBitN, bgBit]

theorem bg_digit_bit (n : ℕ) (i : ℤ) : bgBitN (decide (bgDigit n i = 1)) = bgDigit n i := by
  have := bg_digit_le_one n i
  unfold bgBitN
  by_cases h : bgDigit n i = 1 <;> simp [h] <;> omega

/-- The value of a digit function supported in `[−H, H]`. -/
theorem bg_value_split (e : ℤ → ℕ) (H : ℕ) (he : ∀ i : ℤ, (H : ℤ) < |i| → e i = 0) :
    ∑ᶠ i : ℤ, (e i : ℝ) * goldenRatio ^ i = e 0 + ∑ k ∈ Finset.range H,
      (e ((k : ℤ) + 1) : ℝ) * goldenRatio ^ (k + 1) +
      ∑ k ∈ Finset.range H, (e (-((k : ℤ) + 1)) : ℝ) * (goldenRatio ^ (k + 1))⁻¹ := by
  rw [bg_finsum_split (fun i => (e i : ℝ) * goldenRatio ^ i) H (fun i hi => by rw [he i hi]; simp)]
  have h1 : ∀ k : ℕ, goldenRatio ^ ((k : ℤ) + 1) = goldenRatio ^ (k + 1) := fun k => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have h2 : ∀ k : ℕ, goldenRatio ^ (-((k : ℤ) + 1)) = (goldenRatio ^ (k + 1))⁻¹ := fun k => by
    rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  simp only [zpow_zero, mul_one, h1, h2]

/-! ## Part (4): uniqueness of the accepting output -/

theorem bg_accept_unique (n H : ℕ) (hH : Even H)
    (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) (ps rs : List Bool) (d0 : Bool)
    (hacc : BgAccepts (bgZeckWord n H) ps rs d0) :
    ps = bgPWord n H ∧ rs = bgRWord n H ∧ d0 = decide (bgDigit n 0 = 1) := by
  obtain ⟨hpl, hrl, s, hrun, hterm⟩ := hacc
  have hzl : (bgZeckWord n H).length = H := bgWordOf_length _ _
  rw [hzl] at hpl hrl
  obtain ⟨P', hP'⟩ : ∃ P' : ℕ → Bool, P' = fun i => if i ≤ H then ps.getD (H - i) false
      else false := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℕ → Bool, R' = fun i => if i ≤ H then rs.getD (H - i) false
      else false := ⟨_, rfl⟩
  have hps : ps = bgWordOf P' H := by
    conv_lhs => rw [← bgWordOf_list ps]
    rw [hpl]
    exact bgWordOf_congr fun i _ hi => by simp [hP', hi]
  have hrs : rs = bgWordOf R' H := by
    conv_lhs => rw [← bgWordOf_list rs]
    rw [hrl]
    exact bgWordOf_congr fun i _ hi => by simp [hR', hi]
  have hrun' : bgRun bgZero (bgTr (bgZeck n) P' R' H) = some s := by
    rw [← bgTriples_wordOf, ← hps, ← hrs]; exact hrun
  have hval := bg_accept_value (bgZeck n) P' R' H hH d0 s hrun' hterm
  rw [← bg_zeck_sum n H (fun i hi => by have := bg_zeck_top n H hz i hi; omega)] at hval
  -- legality
  have hrun0 : bgRun bgZero (bgTr (fun i => bgZeck n (0 + i)) (fun i => P' (0 + i))
      (fun i => R' (0 + i)) H) = some s := by simpa using hrun'
  obtain ⟨hleg, -, hlast, hk0⟩ := bg_run_legal (bgZeck n) P' R' 0 H _ _ hrun0
  obtain ⟨-, -, hd1, hd2, -, -⟩ := bg_terminal_spec hterm
  have hP1 : (d0 && P' 1) = false := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [hP', h0]
    · rw [← (hlast h0).2.1]; simpa using hd1
  have hR1 : (d0 && R' 1) = false := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [hR', h0]
    · rw [← (hlast h0).2.2]; simpa using hd2
  -- the digit function of the output
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℕ, e = fun i => if 0 < i then bgBitN (P' i.toNat)
      else if i = 0 then bgBitN d0 else bgBitN (R' (-i).toNat) := ⟨_, rfl⟩
  have hsupp : ∀ i : ℤ, (H : ℤ) < |i| → e i = 0 := by
    intro i hi
    rw [lt_abs] at hi
    simp only [he]
    rcases hi with hi | hi
    · rw [if_pos (by omega)]; simp [bgBitN, hP', show ¬ i.toNat ≤ H by omega]
    · rw [if_neg (by omega), if_neg (by omega)]; simp [bgBitN, hR', show ¬ (-i).toNat ≤ H by omega]
  have hlegal : BgLegalDigits e := by
    refine ⟨fun i => by simp only [he]; split_ifs <;> simp [bgBitN] <;> split_ifs <;> simp,
      fun i hi => ?_, ?_⟩
    · have hb : ∀ x y : Bool, bgBitN x = 1 → (x && y) = false → bgBitN y = 0 := by
        intro x y h1 h2; cases x <;> cases y <;> simp [bgBitN] at h1 h2 ⊢
      simp only [he] at hi ⊢
      rcases lt_trichotomy i 0 with hneg | rfl | hpos
      · rw [if_neg (by omega), if_neg (by omega)] at hi
        by_cases hi1 : i = -1
        · subst hi1
          simp only [show (-1 : ℤ) + 1 = 0 by norm_num, lt_irrefl, if_false, if_true] at hi ⊢
          apply hb (R' 1) d0 (by simpa using hi)
          rw [Bool.and_comm]; exact hR1
        · rw [if_neg (by omega), if_neg (by omega)]
          set j := (-(i + 1)).toNat with hj
          have hj1 : 1 ≤ j := by omega
          have hi' : (-i).toNat = j + 1 := by omega
          rw [hi'] at hi
          by_cases hjH : j < H
          · have := (hleg j hj1 hjH).2.2
            simp only [zero_add] at this
            exact hb _ _ hi this
          · simp [hR', bgBitN, show ¬ j + 1 ≤ H by omega] at hi
      · simp only [lt_irrefl, if_false, if_true, zero_add, show (0 : ℤ) < 1 by norm_num,
          Int.toNat_one] at hi ⊢
        exact hb d0 (P' 1) hi hP1
      · rw [if_pos hpos] at hi
        rw [if_pos (by omega)]
        set j := i.toNat with hj
        have hj1 : 1 ≤ j := by omega
        rw [show (i + 1).toNat = j + 1 by omega]
        by_cases hjH : j < H
        · have := (hleg j hj1 hjH).2.1
          simp only [zero_add] at this
          exact hb _ _ hi (by rw [Bool.and_comm]; exact this)
        · simp [hP', bgBitN, show ¬ j + 1 ≤ H by omega]
    · apply (Set.finite_Icc (-(H : ℤ)) H).subset
      intro i hi
      simp only [Function.mem_support] at hi
      simp only [Set.mem_Icc]
      by_contra hc
      apply hi
      apply hsupp
      rw [lt_abs]; omega
  have hvalue : (∑ᶠ i : ℤ, (e i : ℝ) * goldenRatio ^ i) = n := by
    rw [bg_value_split e H hsupp, ← hval]
    simp only [he, show ¬ (0 : ℤ) < 0 from lt_irrefl 0, if_false, if_true]
    have h1 : ∀ k : ℕ, (0 : ℤ) < (k : ℤ) + 1 := fun k => by omega
    have h2 : ∀ k : ℕ, ¬ (0 : ℤ) < -((k : ℤ) + 1) := fun k => by omega
    have h3 : ∀ k : ℕ, -((k : ℤ) + 1) ≠ 0 := fun k => by omega
    simp only [h1, h2, h3, if_true, if_false, bg_bitN_cast]
    have h4 : ∀ k : ℕ, ((k : ℤ) + 1).toNat = k + 1 := fun k => by omega
    have h5 : ∀ k : ℕ, (-(-((k : ℤ) + 1))).toNat = k + 1 := fun k => by omega
    simp only [h4, h5]
    ring
  have heq := (bergmanExpansion_holds n).2.2.2 e hlegal hvalue
  have hpos : ∀ i, 1 ≤ i → i ≤ H → P' i = decide (bgDigit n (i : ℤ) = 1) := by
    intro i hi _
    have := congrFun heq (i : ℤ)
    simp only [he, show (0 : ℤ) < (i : ℤ) by omega, if_true, Int.toNat_natCast] at this
    rw [← this]; cases P' i <;> simp [bgBitN]
  have hneg : ∀ i, 1 ≤ i → i ≤ H → R' i = decide (bgDigit n (-(i : ℤ)) = 1) := by
    intro i hi _
    have := congrFun heq (-(i : ℤ))
    simp only [he, show ¬ (0 : ℤ) < -(i : ℤ) by omega, if_false,
      show -(i : ℤ) ≠ 0 by omega, neg_neg, Int.toNat_natCast] at this
    rw [← this]; cases R' i <;> simp [bgBitN]
  have hzero : d0 = decide (bgDigit n 0 = 1) := by
    have := congrFun heq 0
    simp only [he, lt_irrefl, if_false, if_true] at this
    rw [← this]; cases d0 <;> simp [bgBitN]
  exact ⟨hps.trans (bgWordOf_congr hpos), hrs.trans (bgWordOf_congr hneg), hzero⟩

/-! ## Part (3): the path cost -/

theorem bg_accept_cost (n H : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) :
    (bgPathCost (bgPWord n H) (bgRWord n H) (decide (bgDigit n 0 = 1)) : ℤ) = bergmanSum n := by
  rw [bg_expansion_sum, bg_finsum_split (fun i => (bgDigit n i : ℤ)) H
    (fun i hi => by rw [bg_digits_high n H hz i hi]; simp)]
  unfold bgPathCost
  have hP : bgPWord n H = bgWordOf (fun i => decide (bgDigit n (i : ℤ) = 1)) H := rfl
  have hR : bgRWord n H = bgWordOf (fun i => decide (bgDigit n (-(i : ℤ)) = 1)) H := rfl
  rw [hP, hR, bgWordOf_count, bgWordOf_count]
  push_cast
  have e1 : ∀ x : ℤ, ((if decide (bgDigit n x = 1) = true then 1 else 0 : ℕ) : ℤ) =
      (bgDigit n x : ℤ) := by
    intro x; have := bg_digit_bit n x; unfold bgBitN at this; exact_mod_cast this
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at e1 ⊢
  simp only [e1]
  ring

/-! ## Part (2): existence of the accepting path -/

theorem bgA_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at this

theorem bgA_sqrt5 : (2236 / 1000 : ℝ) < √5 ∧ √5 < (22361 / 10000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem bgA_gold : (1618 / 1000 : ℝ) < goldenRatio ∧ goldenRatio < (16181 / 10000 : ℝ) := by
  obtain ⟨h1, h2⟩ := bgA_sqrt5
  unfold goldenRatio; constructor <;> linarith

/-- Paper: `cllt:bgtrans`, "the carry bounds": two real bounds `|X|, |X'| < 9` on the
two embeddings of `a + bφ` give the integer box `bgCarryBound`. -/
theorem bg_box (a b : ℤ) (h1 : |bgV goldenRatio a b| < 9) (h2 : |bgV goldenConj a b| < 9) :
    bgCarryBound a b = true := by
  obtain ⟨g1, g2⟩ := bgA_gold
  unfold bgV at h1 h2
  rw [← one_sub_goldenConj] at h2
  rw [abs_lt] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have hg : (0 : ℝ) ≤ 2 * goldenRatio - 1 := by linarith
  have hb1 : b ≤ 8 := by
    by_contra hb
    have h9 : (9 : ℝ) ≤ b := by exact_mod_cast (by omega : (9 : ℤ) ≤ b)
    nlinarith [mul_le_mul_of_nonneg_right h9 hg]
  have hb2 : -8 ≤ b := by
    by_contra hb
    have h9 : (b : ℝ) ≤ -9 := by exact_mod_cast (by omega : b ≤ -9)
    nlinarith [mul_le_mul_of_nonneg_right h9 hg]
  have hb1' : (b : ℝ) ≤ 8 := by exact_mod_cast hb1
  have hb2' : (-8 : ℝ) ≤ b := by exact_mod_cast hb2
  have p1 : (0 : ℝ) ≤ (b + 8) * goldenRatio := mul_nonneg (by linarith) (by linarith)
  have p2 : (0 : ℝ) ≤ (8 - b) * goldenRatio := mul_nonneg (by linarith) (by linarith)
  have p3 : (0 : ℝ) ≤ (b + 8) * (20 * goldenRatio - 32) := mul_nonneg (by linarith) (by linarith)
  have p4 : (0 : ℝ) ≤ (8 - b) * (20 * goldenRatio - 32) := mul_nonneg (by linarith) (by linarith)
  have e1 : ((a : ℤ) : ℝ) < 23 := by nlinarith
  have e2 : (-23 : ℝ) < a := by nlinarith
  have e3 : ((20 * a + 32 * b : ℤ) : ℝ) < 241 := by push_cast; nlinarith
  have e4 : (-241 : ℝ) < ((20 * a + 32 * b : ℤ) : ℝ) := by push_cast; nlinarith
  have e5 : ((20 * a - 12 * b : ℤ) : ℝ) < 201 := by push_cast; nlinarith
  have e6 : (-201 : ℝ) < ((20 * a - 12 * b : ℤ) : ℝ) := by push_cast; nlinarith
  have f1 : a < 23 := by exact_mod_cast e1
  have f2 : -23 < a := by exact_mod_cast e2
  have f3 : 20 * a + 32 * b < 241 := by exact_mod_cast e3
  have f4 : -241 < 20 * a + 32 * b := by exact_mod_cast e4
  have f5 : 20 * a - 12 * b < 201 := by exact_mod_cast e5
  have f6 : -201 < 20 * a - 12 * b := by exact_mod_cast e6
  unfold bgCarryBound
  rw [decide_eq_true_iff]
  exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩,
    abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- The value at a cut: positions `k + 1, …, H` with weights `x^{i − k − 1}`. -/
def bgCutV (x : ℝ) (c : ℕ → ℝ) (H k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (H - k), c (k + i + 1) * x ^ i

theorem bgCutV_split (x : ℝ) (c : ℕ → ℝ) (H k : ℕ) (hk : k ≤ H) :
    x ^ (k + 1) * bgCutV x c H k =
      ∑ i ∈ Finset.range H, c (i + 1) * x ^ (i + 1) -
        ∑ i ∈ Finset.range k, c (i + 1) * x ^ (i + 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add, add_sub_cancel_left, bgCutV, Nat.add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show k + i + 1 = k + i + 1 from rfl]; ring

theorem bgCutV_succ (x : ℝ) (c : ℕ → ℝ) (H k : ℕ) (hk : k < H) :
    bgCutV x c H k = c (k + 1) + x * bgCutV x c H (k + 1) := by
  unfold bgCutV
  rw [show H - k = (H - (k + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show k + (i + 1) + 1 = k + 1 + i + 1 by ring, pow_succ]; ring

/-- The two output tracks of the Bergman expansion. -/
noncomputable def bgPT (n i : ℕ) : Bool := decide (bgDigit n (i : ℤ) = 1)

noncomputable def bgRT (n i : ℕ) : Bool := decide (bgDigit n (-(i : ℤ)) = 1)

theorem bg_bit_digit (n : ℕ) (i : ℤ) :
    (bgBit (decide (bgDigit n i = 1)) : ℝ) = (bgDigit n i : ℝ) := by
  rw [← bg_bitN_cast, bg_digit_bit]

theorem bg_bitPT (n j : ℕ) : (bgBit (bgPT n j) : ℝ) = (bgDigit n (j : ℤ) : ℝ) :=
  bg_bit_digit n j

theorem bg_bitRT (n j : ℕ) : (bgBit (bgRT n j) : ℝ) = (bgDigit n (-(j : ℤ)) : ℝ) :=
  bg_bit_digit n _

/-- The step coefficients of the two carries. -/
noncomputable def bgCA (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (2 * x - 1) * (bgBit (bgPT n j) : ℝ) - (bgBit (bgZeck n j) : ℝ)

noncomputable def bgCC (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (2 * x - 1) * (bgSgn j (bgRT n j) : ℝ) - (bgBit (bgZeck n j) : ℝ)

/-- Legal `0/1` sequences. -/
def BgLegalN (f : ℕ → ℕ) : Prop := (∀ i, f i ≤ 1) ∧ ∀ i, f i = 1 → f (i + 1) = 0

theorem bg_legal_down (f : ℕ → ℕ) (hf : BgLegalN f) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f (i + 1) : ℝ) * goldenRatio ^ (i + 1) < goldenRatio ^ (k + 1) := by
  have hg : ∑ i ∈ Finset.range k, ((if i < k then f (k - i) else 0 : ℕ) : ℝ) *
      goldenRatio⁻¹ ^ (i + 1) < 1 := by
    refine bg_legal_tail_lt k (fun i => if i < k then f (k - i) else 0)
      (fun i => by split_ifs <;> simp [hf.1]) (fun i hi => ?_)
    split_ifs at hi with h1
    · split_ifs with h2
      · have h3 := hf.2 (k - (i + 1))
        rw [show k - (i + 1) + 1 = k - i by omega] at h3
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hf.1 (k - (i + 1))) with h | h
        · exact h
        · exact absurd (h3 h) (by rw [hi]; norm_num)
      · rfl
  have key : ∑ i ∈ Finset.range k, (f (i + 1) : ℝ) * goldenRatio ^ (i + 1) =
      goldenRatio ^ (k + 1) * ∑ i ∈ Finset.range k,
        ((if i < k then f (k - i) else 0 : ℕ) : ℝ) * goldenRatio⁻¹ ^ (i + 1) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos hj, show k - 1 - j + 1 = k - j by omega]
    have : goldenRatio ^ (k + 1) = goldenRatio ^ (k - j) * goldenRatio ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this, inv_pow]
    have h0 : goldenRatio ^ (j + 1) ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
    field_simp
  rw [key]
  have hp : 0 < goldenRatio ^ (k + 1) := pow_pos goldenRatio_pos _
  calc _ < goldenRatio ^ (k + 1) * 1 := mul_lt_mul_of_pos_left hg hp
    _ = _ := mul_one _

theorem bg_legal_up (f : ℕ → ℕ) (hf : BgLegalN f) (H : ℕ) :
    ∑ i ∈ Finset.range H, (f (i + 1) : ℝ) * goldenRatio⁻¹ ^ (i + 1) < 1 :=
  bg_legal_tail_lt H (fun i => f (i + 1)) (fun _ => hf.1 _) (fun _ hi => hf.2 _ hi)

theorem bg_legal_up_nonneg (f : ℕ → ℕ) (H : ℕ) :
    0 ≤ ∑ i ∈ Finset.range H, (f (i + 1) : ℝ) * goldenRatio⁻¹ ^ (i + 1) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg bg_inv_phi_pos.le _)

theorem bg_conj_tail (f : ℕ → ℕ) (hf : BgLegalN f) (H : ℕ) :
    |∑ i ∈ Finset.range H, (f (i + 1) : ℝ) * goldenConj ^ (i + 1)| < 1 := by
  calc _ ≤ ∑ i ∈ Finset.range H, |(f (i + 1) : ℝ) * goldenConj ^ (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range H, (f (i + 1) : ℝ) * goldenRatio⁻¹ ^ (i + 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, bg_abs_conj, Nat.abs_cast]
    _ < 1 := bg_legal_up f hf H

theorem bg_inv_tail (f : ℕ → ℕ) (hf : BgLegalN f) (H : ℕ) :
    |∑ i ∈ Finset.range H, (f (i + 1) : ℝ) * (goldenRatio ^ (i + 1))⁻¹| < 1 := by
  simp only [← inv_pow]
  rw [abs_of_nonneg (bg_legal_up_nonneg f H)]
  exact bg_legal_up f hf H

/-- The three legal sequences. -/
noncomputable def bgZN (n i : ℕ) : ℕ := bgBitN (bgZeck n i)

theorem bg_legal_ZN (n : ℕ) : BgLegalN (bgZN n) := by
  refine ⟨fun i => by unfold bgZN bgBitN; split_ifs <;> simp, fun i hi => ?_⟩
  unfold bgZN bgBitN bgZeck at hi ⊢
  by_cases h : i ∈ Nat.zeckendorf n
  · simp [bg_zeck_adj h]
  · simp [h] at hi

theorem bg_legal_PN (n : ℕ) : BgLegalN (fun i => bgDigit n (i : ℤ)) := by
  refine ⟨fun i => bg_digit_le_one n _, fun i hi => ?_⟩
  have := bg_digit_adj' n (i : ℤ) hi
  push_cast; exact this

theorem bg_legal_RN (n : ℕ) : BgLegalN (fun i => bgDigit n (-(i : ℤ))) := by
  refine ⟨fun i => bg_digit_le_one n _, fun i hi => ?_⟩
  dsimp only at hi ⊢
  have := bg_digit_adj n (-((i : ℤ)) - 1) (by rw [show -((i : ℤ)) - 1 + 1 = -(i : ℤ) by ring]; exact hi)
  push_cast; rw [show -((i : ℤ) + 1) = -(i : ℤ) - 1 by ring]; exact this

theorem bg_bitZ (n j : ℕ) : (bgBit (bgZeck n j) : ℝ) = (bgZN n j : ℝ) :=
  (bg_bitN_cast _).symm

/-! ### The two value identities -/

theorem bg_value_split_x (x : ℝ) (e : ℤ → ℕ) (H : ℕ) (he : ∀ i : ℤ, (H : ℤ) < |i| → e i = 0) :
    ∑ᶠ i : ℤ, (e i : ℝ) * x ^ i = e 0 + ∑ k ∈ Finset.range H,
      (e ((k + 1 : ℕ) : ℤ) : ℝ) * x ^ (k + 1) +
      ∑ k ∈ Finset.range H, (e (-((k + 1 : ℕ) : ℤ)) : ℝ) * (x ^ (k + 1))⁻¹ := by
  rw [bg_finsum_split (fun i => (e i : ℝ) * x ^ i) H (fun i hi => by rw [he i hi]; simp)]
  have h1 : ∀ k : ℕ, (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := fun k => by push_cast; ring
  simp only [zpow_zero, mul_one, h1, zpow_neg, zpow_natCast]

/-- The conjugate Bergman identity `∑ e_i ψ^i = n`. -/
theorem bg_value_conj (n H : ℕ) (hs : ∀ i : ℤ, (H : ℤ) < |i| → bgDigit n i = 0) :
    ∑ᶠ i : ℤ, (bgDigit n i : ℝ) * goldenConj ^ i = n := by
  have hsupp : ∀ (x : ℝ) (i : ℤ), (bgDigit n i : ℝ) * x ^ i ≠ 0 →
      -(H : ℤ) ≤ i ∧ i < -(H : ℤ) + ((2 * H + 1 : ℕ) : ℤ) := by
    intro x i hi
    by_contra hc
    apply hi
    have : (H : ℤ) < |i| := by rw [lt_abs]; push_cast at hc; omega
    rw [hs i this]; simp
  have hv := bg_expansion_value n
  rw [bg_finsum_range _ (-(H : ℤ)) (2 * H + 1) (hsupp _)] at hv
  rw [bg_finsum_range _ (-(H : ℤ)) (2 * H + 1) (hsupp _)]
  have hψ0 : goldenConj ≠ 0 := goldenConj_neg.ne
  have hpow : ∀ (x : ℝ), x ≠ 0 → ∀ i : ℕ, x ^ (-(H : ℤ) + (i : ℤ)) * x ^ H = x ^ i := by
    intro x hx i
    rw [← zpow_natCast x H, ← zpow_add₀ hx, ← zpow_natCast]; congr 1; ring
  have h2 : ∑ i ∈ Finset.range (2 * H + 1), ((bgDigit n (-(H : ℤ) + i) : ℤ) : ℝ) *
      goldenRatio ^ i = ((n : ℤ) : ℝ) * goldenRatio ^ H := by
    rw [Int.cast_natCast, ← hv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hpow _ goldenRatio_ne_zero, Int.cast_natCast]
  have h3 := bg_conj_sum (fun i => (bgDigit n (-(H : ℤ) + i) : ℤ)) (2 * H + 1) n H h2
  have hψH : goldenConj ^ H ≠ 0 := pow_ne_zero _ hψ0
  apply mul_right_cancel₀ hψH
  rw [Finset.sum_mul]
  simp only [Int.cast_natCast] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, hpow _ hψ0]

theorem bg_sgn_phi (j : ℕ) (r : Bool) :
    (bgSgn j r : ℝ) * goldenRatio ^ j = (bgBit r : ℝ) * (goldenConj ^ j)⁻¹ := by
  have h : goldenConj = -goldenRatio⁻¹ := by rw [inv_goldenRatio]; ring
  rw [← inv_pow, h, inv_neg, inv_inv, neg_pow]
  unfold bgSgn
  rcases Nat.even_or_odd j with he | ho
  · rw [if_neg (Nat.not_odd_iff_even.2 he), he.neg_one_pow]; ring
  · rw [if_pos ho, ho.neg_one_pow]; push_cast; ring

theorem bg_sqrt5_fib (j : ℕ) :
    √5 * (Nat.fib j : ℝ) = goldenRatio ^ j - goldenConj ^ j := by
  rw [coe_fib_eq]; field_simp

theorem bg_two_phi : 2 * goldenRatio - 1 = √5 := by unfold goldenRatio; ring

theorem bg_two_psi : 2 * goldenConj - 1 = -√5 := by unfold goldenConj; ring

/-- The total of the first carry, `∑ (√5 p_j − z_j) φ^j`. -/
theorem bg_totA (n H : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) :
    ∑ i ∈ Finset.range H, bgCA n goldenRatio (i + 1) * goldenRatio ^ (i + 1) =
      -∑ i ∈ Finset.range H, (bgBit (bgZeck n (i + 1)) : ℝ) * goldenConj ^ (i + 1) -
        √5 * (bgDigit n 0 : ℝ) -
        √5 * ∑ i ∈ Finset.range H, (bgDigit n (-((i + 1 : ℕ) : ℤ)) : ℝ) *
          (goldenRatio ^ (i + 1))⁻¹ := by
  have hB := bg_value_split_x goldenRatio (bgDigit n) H (bg_digits_high n H hz)
  rw [bg_expansion_value] at hB
  have hZ := bg_zeck_sum n H (fun i hi => by have := bg_zeck_top n H hz i hi; omega)
  have hterm : ∀ i : ℕ, bgCA n goldenRatio (i + 1) * goldenRatio ^ (i + 1) =
      √5 * ((bgDigit n ((i + 1 : ℕ) : ℤ) : ℝ) * goldenRatio ^ (i + 1) +
        (bgDigit n (-((i + 1 : ℕ) : ℤ)) : ℝ) * (goldenRatio ^ (i + 1))⁻¹ -
        (bgBit (bgZeck n (i + 1)) : ℝ) * (Nat.fib (i + 1) : ℝ)) -
      (bgBit (bgZeck n (i + 1)) : ℝ) * goldenConj ^ (i + 1) -
      √5 * ((bgDigit n (-((i + 1 : ℕ) : ℤ)) : ℝ) * (goldenRatio ^ (i + 1))⁻¹) := by
    intro i
    have hf := bg_sqrt5_fib (i + 1)
    unfold bgCA
    rw [bg_two_phi, bg_bitPT]
    linear_combination (bgBit (bgZeck n (i + 1)) : ℝ) * hf
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hZ]
  linear_combination -√5 * hB

/-- The total of the second carry, `∑ (√5 (−1)^j r_j − z_j) φ^j`. -/
theorem bg_totC (n H : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) :
    ∑ i ∈ Finset.range H, bgCC n goldenRatio (i + 1) * goldenRatio ^ (i + 1) =
      -∑ i ∈ Finset.range H, (bgBit (bgZeck n (i + 1)) : ℝ) * goldenConj ^ (i + 1) -
        √5 * (bgDigit n 0 : ℝ) -
        √5 * ∑ i ∈ Finset.range H, (bgDigit n ((i + 1 : ℕ) : ℤ) : ℝ) * goldenConj ^ (i + 1) := by
  have hB := bg_value_split_x goldenConj (bgDigit n) H (bg_digits_high n H hz)
  rw [bg_value_conj n H (bg_digits_high n H hz)] at hB
  have hZ := bg_zeck_sum n H (fun i hi => by have := bg_zeck_top n H hz i hi; omega)
  have hterm : ∀ i : ℕ, bgCC n goldenRatio (i + 1) * goldenRatio ^ (i + 1) =
      √5 * ((bgDigit n ((i + 1 : ℕ) : ℤ) : ℝ) * goldenConj ^ (i + 1) +
        (bgDigit n (-((i + 1 : ℕ) : ℤ)) : ℝ) * (goldenConj ^ (i + 1))⁻¹ -
        (bgBit (bgZeck n (i + 1)) : ℝ) * (Nat.fib (i + 1) : ℝ)) -
      (bgBit (bgZeck n (i + 1)) : ℝ) * goldenConj ^ (i + 1) -
      √5 * ((bgDigit n ((i + 1 : ℕ) : ℤ) : ℝ) * goldenConj ^ (i + 1)) := by
    intro i
    have hf := bg_sqrt5_fib (i + 1)
    have hs := bg_sgn_phi (i + 1) (bgRT n (i + 1))
    rw [bg_bitRT] at hs
    unfold bgCC
    rw [bg_two_phi]
    linear_combination √5 * hs + (bgBit (bgZeck n (i + 1)) : ℝ) * hf
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hZ]
  linear_combination -√5 * hB

/-- The terminal identity `φX₀ − (φY₀)' + √5 d₀ = 0` of the two carries at cut `0`. -/
theorem bg_term_total (n H : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) :
    goldenRatio * bgCutV goldenRatio (bgCA n goldenRatio) H 0 -
      goldenConj * bgCutV goldenConj (bgCC n goldenConj) H 0 + √5 * (bgDigit n 0 : ℝ) = 0 := by
  have hB := bg_value_split_x goldenRatio (bgDigit n) H (bg_digits_high n H hz)
  rw [bg_expansion_value] at hB
  have hZ := bg_zeck_sum n H (fun i hi => by have := bg_zeck_top n H hz i hi; omega)
  have h1 := bgCutV_split goldenRatio (bgCA n goldenRatio) H 0 (Nat.zero_le _)
  have h2 := bgCutV_split goldenConj (bgCC n goldenConj) H 0 (Nat.zero_le _)
  simp only [zero_add, pow_one, Finset.range_zero, Finset.sum_empty, sub_zero] at h1 h2
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : ℕ, bgCA n goldenRatio (i + 1) * goldenRatio ^ (i + 1) -
      bgCC n goldenConj (i + 1) * goldenConj ^ (i + 1) =
      √5 * ((bgDigit n ((i + 1 : ℕ) : ℤ) : ℝ) * goldenRatio ^ (i + 1) +
        (bgDigit n (-((i + 1 : ℕ) : ℤ)) : ℝ) * (goldenRatio ^ (i + 1))⁻¹ -
        (bgBit (bgZeck n (i + 1)) : ℝ) * (Nat.fib (i + 1) : ℝ)) := by
    intro i
    have hf := bg_sqrt5_fib (i + 1)
    have hs := bg_sgn_conj (i + 1) (bgRT n (i + 1))
    rw [bg_bitRT] at hs
    unfold bgCA bgCC
    rw [bg_two_phi, bg_two_psi, bg_bitPT]
    linear_combination √5 * hs + (bgBit (bgZeck n (i + 1)) : ℝ) * hf
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← hZ]
  linear_combination -√5 * hB

/-! ### Bounds at the cuts -/

theorem bg_cut_phi_bound (cut T L : ℝ) (k : ℕ) (hT : |T| < 1 + 2 * √5)
    (hL : |L| < (√5 + 1) * goldenRatio ^ (k + 1))
    (h : goldenRatio ^ (k + 1) * cut = T - L) : |cut| < 9 := by
  have hP : 1 ≤ goldenRatio ^ (k + 1) := one_le_pow₀ one_lt_goldenRatio.le
  obtain ⟨g1, g2⟩ := bgA_sqrt5
  rw [abs_lt] at hT hL ⊢
  obtain ⟨hT1, hT2⟩ := hT
  obtain ⟨hL1, hL2⟩ := hL
  have q : (0 : ℝ) ≤ (goldenRatio ^ (k + 1) - 1) * (8 - √5) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ goldenRatio ^ (k + 1))
    nlinarith
  · by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ goldenRatio ^ (k + 1))
    nlinarith

theorem bg_tot_bound (T Z e S : ℝ) (h : T = -Z - √5 * e - √5 * S) (hZ : |Z| < 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hS : |S| < 1) : |T| < 1 + 2 * √5 := by
  have h5 : 0 < √5 := by positivity
  rw [abs_lt] at hZ hS ⊢
  have a1 := mul_lt_mul_of_pos_left hS.1 h5
  have a2 := mul_lt_mul_of_pos_left hS.2 h5
  have a3 := mul_le_mul_of_nonneg_left he1 h5.le
  have a4 := mul_nonneg h5.le he0
  constructor <;> nlinarith

theorem bg_low_bound (u : ℕ → ℝ) (f g : ℕ → ℕ) (hf : BgLegalN f) (hg : BgLegalN g)
    (hu : ∀ j, |u j| ≤ f j) (k : ℕ) :
    |∑ i ∈ Finset.range k, (√5 * u (i + 1) - (g (i + 1) : ℝ)) * goldenRatio ^ (i + 1)| <
      (√5 + 1) * goldenRatio ^ (k + 1) := by
  have hφ := goldenRatio_pos
  have h1 := bg_legal_down f hf k
  have h2 := bg_legal_down g hg k
  have h5 := Real.sqrt_nonneg 5
  calc _ ≤ ∑ i ∈ Finset.range k, |(√5 * u (i + 1) - (g (i + 1) : ℝ)) * goldenRatio ^ (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range k, (√5 * ((f (i + 1) : ℝ) * goldenRatio ^ (i + 1)) +
          (g (i + 1) : ℝ) * goldenRatio ^ (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_pos (pow_pos hφ _)]
        have : |√5 * u (i + 1) - (g (i + 1) : ℝ)| ≤ √5 * f (i + 1) + g (i + 1) := by
          calc _ ≤ |√5 * u (i + 1)| + |(g (i + 1) : ℝ)| := bgA_abs_sub _ _
            _ ≤ _ := by
              rw [abs_mul, abs_of_nonneg h5, Nat.abs_cast]
              have := mul_le_mul_of_nonneg_left (hu (i + 1)) h5
              linarith
        have hp := pow_pos hφ (i + 1)
        nlinarith
    _ = √5 * ∑ i ∈ Finset.range k, (f (i + 1) : ℝ) * goldenRatio ^ (i + 1) +
          ∑ i ∈ Finset.range k, (g (i + 1) : ℝ) * goldenRatio ^ (i + 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ < √5 * goldenRatio ^ (k + 1) + goldenRatio ^ (k + 1) := by
        have := mul_le_mul_of_nonneg_left h1.le h5
        linarith
    _ = (√5 + 1) * goldenRatio ^ (k + 1) := by ring

theorem bg_sgn_abs (j : ℕ) (r : Bool) : |(bgSgn j r : ℝ)| = (bgBit r : ℝ) := by
  unfold bgSgn bgBit; split_ifs <;> simp

theorem bg_cutA_phi (n H k : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) (hk : k ≤ H) :
    |bgCutV goldenRatio (bgCA n goldenRatio) H k| < 9 := by
  have hs := bgCutV_split goldenRatio (bgCA n goldenRatio) H k hk
  rw [bg_totA n H hz] at hs
  refine bg_cut_phi_bound _ _ _ k (bg_tot_bound _ _ _ _ rfl ?_ (Nat.cast_nonneg _) ?_ ?_) ?_ hs
  · simpa only [bg_bitZ] using bg_conj_tail (bgZN n) (bg_legal_ZN n) H
  · exact_mod_cast bg_digit_le_one n 0
  · have := bg_inv_tail (fun i => bgDigit n (-(i : ℤ))) (bg_legal_RN n) H
    simpa only [Nat.cast_add, Nat.cast_one] using this
  · have hc : ∀ j, bgCA n goldenRatio j = √5 * (bgDigit n (j : ℤ) : ℝ) - (bgZN n j : ℝ) := by
      intro j; unfold bgCA; rw [bg_two_phi, bg_bitPT, bg_bitZ]
    simp only [hc]
    exact bg_low_bound (fun j => (bgDigit n (j : ℤ) : ℝ)) _ _ (bg_legal_PN n) (bg_legal_ZN n)
      (fun j => by simp) k

theorem bg_cutC_phi (n H k : ℕ) (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) (hk : k ≤ H) :
    |bgCutV goldenRatio (bgCC n goldenRatio) H k| < 9 := by
  have hs := bgCutV_split goldenRatio (bgCC n goldenRatio) H k hk
  rw [bg_totC n H hz] at hs
  refine bg_cut_phi_bound _ _ _ k (bg_tot_bound _ _ _ _ rfl ?_ (Nat.cast_nonneg _) ?_ ?_) ?_ hs
  · simpa only [bg_bitZ] using bg_conj_tail (bgZN n) (bg_legal_ZN n) H
  · exact_mod_cast bg_digit_le_one n 0
  · have := bg_conj_tail (fun i => bgDigit n (i : ℤ)) (bg_legal_PN n) H
    simpa only [Nat.cast_add, Nat.cast_one] using this
  · have hc : ∀ j, bgCC n goldenRatio j = √5 * (bgSgn j (bgRT n j) : ℝ) - (bgZN n j : ℝ) := by
      intro j; unfold bgCC; rw [bg_two_phi, bg_bitZ]
    simp only [hc]
    exact bg_low_bound (fun j => (bgSgn j (bgRT n j) : ℝ)) _ _ (bg_legal_RN n) (bg_legal_ZN n)
      (fun j => by rw [bg_sgn_abs, bg_bitRT]) k

theorem bg_cut_conj (c : ℕ → ℝ) (H k : ℕ) (hc : ∀ j, |c j| ≤ √5 + 1) :
    |bgCutV goldenConj c H k| < 9 := by
  obtain ⟨g1, g2⟩ := bgA_gold
  obtain ⟨s1, s2⟩ := bgA_sqrt5
  have hφ2 : goldenRatio ^ 2 < 26181 / 10000 := by rw [goldenRatio_sq]; linarith
  unfold bgCutV
  calc _ ≤ ∑ i ∈ Finset.range (H - k), |c (k + i + 1) * goldenConj ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (H - k), (√5 + 1) * goldenRatio⁻¹ ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_pow, bg_abs_conj]
        exact mul_le_mul_of_nonneg_right (hc _) (pow_nonneg bg_inv_phi_pos.le _)
    _ = (√5 + 1) * ∑ i ∈ Finset.range (H - k), goldenRatio⁻¹ ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ (√5 + 1) * goldenRatio ^ 2 :=
        mul_le_mul_of_nonneg_left (bg_geom_le _) (by positivity)
    _ < 9 := by nlinarith

theorem bg_bit01 (x : Bool) : (bgBit x : ℝ) = 0 ∨ (bgBit x : ℝ) = 1 := by
  cases x <;> simp [bgBit]

theorem bg_cA_conj (n j : ℕ) : |bgCA n goldenConj j| ≤ √5 + 1 := by
  have h5 := Real.sqrt_nonneg 5
  unfold bgCA
  rw [bg_two_psi]
  rcases bg_bit01 (bgPT n j) with h | h <;> rcases bg_bit01 (bgZeck n j) with h' | h' <;>
    rw [h, h'] <;> rw [abs_le] <;> constructor <;> linarith

theorem bg_cC_conj (n j : ℕ) : |bgCC n goldenConj j| ≤ √5 + 1 := by
  have h5 := Real.sqrt_nonneg 5
  unfold bgCC
  rw [bg_two_psi]
  have hs : (bgSgn j (bgRT n j) : ℝ) = 0 ∨ (bgSgn j (bgRT n j) : ℝ) = 1 ∨
      (bgSgn j (bgRT n j) : ℝ) = -1 := by
    unfold bgSgn bgBit; split_ifs <;> simp
  rcases hs with h | h | h <;> rcases bg_bit01 (bgZeck n j) with h' | h' <;>
    rw [h, h'] <;> rw [abs_le] <;> constructor <;> linarith

/-! ### The accepting run -/

theorem bg_tracks_legal (n i : ℕ) :
    (bgZeck n (i + 1) && bgZeck n i) = false ∧ (bgPT n (i + 1) && bgPT n i) = false ∧
      (bgRT n (i + 1) && bgRT n i) = false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bgZeck
    by_cases h : i ∈ Nat.zeckendorf n
    · simp [bg_zeck_adj h]
    · simp [h]
  · unfold bgPT
    by_cases h : bgDigit n (i : ℤ) = 1
    · have := bg_digit_adj' n _ h
      simp [h, this]
    · simp [h]
  · unfold bgRT
    by_cases h : bgDigit n (-(i : ℤ)) = 1
    · have := bg_digit_adj n (-((i + 1 : ℕ) : ℤ))
        (by rw [show -((i + 1 : ℕ) : ℤ) + 1 = -(i : ℤ) by push_cast; ring]; exact h)
      have this' : bgDigit n (-1 + -(i : ℤ)) = 0 := by
        rw [show (-1 + -(i : ℤ)) = -((i + 1 : ℕ) : ℤ) by push_cast; ring]; exact this
      simp [h, this']
    · simp [h]

/-- The carries of a prefix run are the values at the cut. -/
theorem bg_run_cut (n H m j : ℕ) (hmj : m + j = H) (hH : ¬ Odd H) (s : BgState)
    (hs : bgRun bgZero (bgTr (fun i => bgZeck n (m + i)) (fun i => bgPT n (m + i))
      (fun i => bgRT n (m + i)) j) = some s) (x : ℝ) (hx : x ^ 2 = x + 1) :
    bgV x s.a s.b = bgCutV x (bgCA n x) H m ∧ bgV x s.c s.d = bgCutV x (bgCC n x) H m ∧
      s.t = decide (Odd m) := by
  have ht : bgZero.t = decide (Odd (m + j)) := by rw [hmj]; simp [bgZero, hH]
  obtain ⟨h1, h2, h3⟩ := bg_run_inv x hx (bgZeck n) (bgPT n) (bgRT n) m j bgZero s hs ht
  have h0 : bgV x bgZero.a bgZero.b = 0 := by simp [bgZero, bgV]
  have h0' : bgV x bgZero.c bgZero.d = 0 := by simp [bgZero, bgV]
  rw [h0, mul_zero, zero_add] at h1
  rw [h0', mul_zero, zero_add] at h2
  refine ⟨h1.trans ?_, h2.trans ?_, h3⟩
  · unfold bgCutV bgCA; rw [show H - m = j by omega]
  · unfold bgCutV bgCC; rw [show H - m = j by omega]

theorem bg_accept_exists (n H : ℕ) (hH : Even H)
    (hz : ∀ i : ℕ, H < i + 6 → bgZeck n i = false) :
    BgAccepts (bgZeckWord n H) (bgPWord n H) (bgRWord n H) (decide (bgDigit n 0 = 1)) := by
  have hZw : bgZeckWord n H = bgWordOf (bgZeck n) H := rfl
  have hPw : bgPWord n H = bgWordOf (bgPT n) H := rfl
  have hRw : bgRWord n H = bgWordOf (bgRT n) H := rfl
  refine ⟨by rw [hPw, hZw, bgWordOf_length, bgWordOf_length],
    by rw [hRw, hZw, bgWordOf_length, bgWordOf_length], ?_⟩
  rw [hZw, hPw, hRw, bgTriples_wordOf]
  have hHe : ¬ Odd H := Nat.not_odd_iff_even.2 hH
  have key : ∀ j, j ≤ H → ∃ s, bgRun bgZero (bgTr (fun i => bgZeck n (H - j + i))
      (fun i => bgPT n (H - j + i)) (fun i => bgRT n (H - j + i)) j) = some s := by
    intro j
    induction j with
    | zero => intro _; exact ⟨bgZero, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, hs⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, m = H - (j + 1) := ⟨_, rfl⟩
      rw [show H - j = m + 1 by omega] at hs
      rw [← hm, bgTr_shift_succ (bgZeck n) (bgPT n) (bgRT n) m j, bgRun_append, hs,
        Option.bind_some]
      have eA := bg_run_cut n H (m + 1) j (by omega) hHe s hs
      obtain ⟨-, -, hlast, hk0⟩ := bg_run_legal (bgZeck n) (bgPT n) (bgRT n) (m + 1) j _ _ hs
      have hst := (eA goldenRatio goldenRatio_sq).2.2
      have hsg : (if s.t then -bgBit (bgRT n (m + 1)) else bgBit (bgRT n (m + 1))) =
          bgSgn (m + 1) (bgRT n (m + 1)) := by
        rw [hst, bgSgn]; by_cases h : Odd (m + 1) <;> simp [h]
      have nA : ∀ x : ℝ, x ^ 2 = x + 1 → bgV x (s.b - bgBit (bgPT n (m + 1)) -
          bgBit (bgZeck n (m + 1))) (s.a + s.b + 2 * bgBit (bgPT n (m + 1))) =
          bgCutV x (bgCA n x) H m := by
        intro x hx
        rw [bgV_step x hx, (eA x hx).1, bgCutV_succ x _ H m (by omega)]
        unfold bgCA; ring
      have nC : ∀ x : ℝ, x ^ 2 = x + 1 → bgV x (s.d - bgSgn (m + 1) (bgRT n (m + 1)) -
          bgBit (bgZeck n (m + 1))) (s.c + s.d + 2 * bgSgn (m + 1) (bgRT n (m + 1))) =
          bgCutV x (bgCC n x) H m := by
        intro x hx
        rw [bgV_step x hx, (eA x hx).2.1, bgCutV_succ x _ H m (by omega)]
        unfold bgCC; ring
      have h1 : (s.i0 && bgZeck n (m + 1) || s.j0 && bgPT n (m + 1) ||
          s.k0 && bgRT n (m + 1)) = false := by
        rcases Nat.eq_zero_or_pos j with h0 | hj0
        · rw [hk0 h0]; simp [bgZero]
        · obtain ⟨e1, e2, e3⟩ := hlast hj0
          obtain ⟨l1, l2, l3⟩ := bg_tracks_legal n (m + 1)
          rw [e1, e2, e3, l1, l2, l3]; rfl
      have h2 := bg_box _ _ (by rw [nA _ goldenRatio_sq]; exact bg_cutA_phi n H m hz (by omega))
        (by rw [nA _ goldenConj_sq]; exact bg_cut_conj _ H m (bg_cA_conj n))
      have h3 : bgCarryBound (s.d - (if s.t then -bgBit (bgRT n (m + 1)) else
          bgBit (bgRT n (m + 1))) - bgBit (bgZeck n (m + 1)))
          (s.c + s.d + 2 * (if s.t then -bgBit (bgRT n (m + 1)) else
          bgBit (bgRT n (m + 1)))) = true := by
        rw [hsg]
        exact bg_box _ _ (by rw [nC _ goldenRatio_sq]; exact bg_cutC_phi n H m hz (by omega))
          (by rw [nC _ goldenConj_sq]; exact bg_cut_conj _ H m (bg_cC_conj n))
      rw [bgRun_cons, bgStep_of_spec s _ _ _ h1 h2 h3, Option.bind_some]
      exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := key H le_rfl
  rw [Nat.sub_self] at hs
  refine ⟨s, by simpa using hs, ?_⟩
  have eA := bg_run_cut n H 0 H (by omega) hHe s hs
  obtain ⟨-, -, hlast, hk0⟩ := bg_run_legal (bgZeck n) (bgPT n) (bgRT n) 0 H _ _ hs
  have hT := bg_terminal_alg s.a s.b s.c s.d (bgBit (decide (bgDigit n 0 = 1)))
  rw [(eA _ goldenRatio_sq).1, (eA _ goldenConj_sq).2.1, bg_bit_digit,
    bg_term_total n H hz] at hT
  obtain ⟨hp, hq⟩ := bg_int_phi_zero hT.symm
  have hst := (eA goldenRatio goldenRatio_sq).2.2
  have hd1 : (decide (bgDigit n 0 = 1) && bgPT n 1) = false := by
    by_cases h : bgDigit n 0 = 1
    · have := bg_digit_adj' n 0 h
      rw [zero_add] at this
      have h' : bgPT n 1 = false := by
        unfold bgPT; rw [decide_eq_false_iff_not, Nat.cast_one, this]; norm_num
      rw [h', Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  have hd2 : (decide (bgDigit n 0 = 1) && bgRT n 1) = false := by
    by_cases h : bgDigit n 0 = 1
    · have := bg_digit_adj n (-1) (by rw [show (-1 : ℤ) + 1 = 0 by norm_num]; exact h)
      have h' : bgRT n 1 = false := by
        unfold bgRT
        rw [decide_eq_false_iff_not, show -((1 : ℕ) : ℤ) = -1 by norm_num, this]; norm_num
      rw [h', Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  unfold bgTerminal
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos H with h0 | hH0
  · have := hk0 h0
    subst this
    refine ⟨⟨⟨⟨⟨rfl, rfl⟩, by simp [bgZero]⟩, by simp [bgZero]⟩, hp⟩, hq⟩
  · obtain ⟨e1, e2, e3⟩ := hlast hH0
    have hz1 : bgZeck n 1 = false := by
      unfold bgZeck
      simp only [decide_eq_false_iff_not]
      intro h; have := bg_zeck_ge_two h; omega
    refine ⟨⟨⟨⟨⟨by rw [hst]; simp, by rw [e1]; exact hz1⟩, by rw [e2]; exact hd1⟩,
      by rw [e3]; exact hd2⟩, hp⟩, hq⟩

/-! ## The statement -/

/-- Paper: `cllt:bgtrans` ("A finite calculation with two carries"). For even `H` with
`z_i = 0` for `i > H − 6`: the Bergman expansion of `n` lives in `[−H, H]`; the pair of output
tracks `(p, r)` of the Bergman expansion with central digit `d₀` is accepted on the
Zeckendorf input word; its path cost is `S_φ(n)`; and it is the only accepted output. -/
theorem bgTransAccept_holds : BgTransAcceptStatement := by
  intro n H hH hz
  exact ⟨bg_digits_high n H hz, bg_accept_exists n H hH hz, bg_accept_cost n H hz,
    fun ps rs d0 hacc => bg_accept_unique n H hH hz ps rs d0 hacc⟩

end GelfondSarnak.LocalLaws
