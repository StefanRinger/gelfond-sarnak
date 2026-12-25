import GelfondSarnak.PisotResidues.ZeckendorfUnif
import GelfondSarnak.PisotNumeration.CFPrVFinal
import GelfondSarnak.PisotNumeration.COstDigits
import GelfondSarnak.Barge.Main
import GelfondSarnak.Unconditional.GRHProved

/-!
# Corollary `c:zeckendorf-prime-letters`

Paper, Corollary `c:zeckendorf-prime-letters` ("Prime letters in primitive
Zeckendorf-automatic words"). "The Fibonacci recurrence is the golden-ratio Ostrowski system":
for the partial quotients `a_i = 1` the convergent denominators are `q_j = F_{j+1}` and the
Ostrowski digits are the Zeckendorf digits (`zk_digit`); the canonical Ostrowski word is the
Zeckendorf word followed by the digit `d_0 = 0` (`zk_word`), so a Zeckendorf-automatic sequence is
the output of an automaton on an eventually periodic Ostrowski system (`zk_isOst`). The unit base
gives `N = 1`, and master:C (iii) with the uniform modulus constant
(`cfprv_ostThree_of`, from `Barge.weakFiniteness_holds` and `Unconditional.grhDirichlet`) gives
the fixed-cylinder clause; the letter clause is its case `h = 1`, `Φ = 1_{x_0 = A}`, `P(n) = n`,
`b = 0`; the progression means come from c:primitive-means.

Final statements: `czeckendorfPrimeLettersUnif_holds : CZeckendorfPrimeLettersUnifStatement` and
`czeckendorfPrimeLetters_holds : CZeckendorfPrimeLettersStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets
  GelfondSarnak.Automata Finset Filter Topology

/-- The golden-ratio partial quotients `a_i = 1`. -/
def zkA : ℕ → ℕ := fun _ => 1

theorem zk_bounded : Bounded zkA 1 := ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩

/-- `q_j = F_{j+1}` for `a ≡ 1`. -/
theorem zk_q : ∀ j, q zkA j = Nat.fib (j + 1)
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [q, zk_q (j + 1), zk_q j, Nat.fib_add_two (n := j + 1)]
    simp only [zkA, one_mul]
    ring

/-! ### Zeckendorf representations -/

/-- Separation of the indices of a Zeckendorf representation. -/
theorem zk_pairwise_sep {l : List ℕ} (hl : l.Pairwise (fun a b => b + 2 ≤ a)) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → y + 2 ≤ x ∨ x + 2 ≤ y := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    intro x hx y hy hxy
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact Or.inl (hl.1 y hy)
    · exact Or.inr (hl.1 x hx)
    · exact ih hl.2 x hx y hy hxy

/-- Transitivity of `b + 2 ≤ a` (copied from the local instance of
`Mathlib/Data/Nat/Fib/Zeckendorf.lean`). -/
local instance zkTrans : IsTrans ℕ fun a b ↦ b + 2 ≤ a where
  trans _a _b _c hba hcb := by omega

theorem zk_chain_pairwise {l : List ℕ} (hl : (l ++ [0]).IsChain (fun a b => b + 2 ≤ a)) :
    (l ++ [0]).Pairwise (fun a b => b + 2 ≤ a) :=
  hl.pairwise

theorem zk_rep_pairwise (v : ℕ) : (Nat.zeckendorf v ++ [0]).Pairwise (fun a b => b + 2 ≤ a) :=
  zk_chain_pairwise (Nat.isZeckendorfRep_zeckendorf v)

theorem zk_ge_two {v x : ℕ} (hx : x ∈ Nat.zeckendorf v) : 2 ≤ x := by
  have h := zk_rep_pairwise v
  rw [List.pairwise_append] at h
  exact h.2.2 x hx 0 (List.mem_singleton_self 0)

theorem zk_nodup (v : ℕ) : (Nat.zeckendorf v).Nodup := by
  have h := (List.pairwise_append.1 (zk_rep_pairwise v)).1
  exact h.imp fun hab => by omega

theorem zk_sep {v x y : ℕ} (hx : x ∈ Nat.zeckendorf v) (hy : y ∈ Nat.zeckendorf v)
    (hxy : x ≠ y) : y + 2 ≤ x ∨ x + 2 ≤ y :=
  zk_pairwise_sep (List.pairwise_append.1 (zk_rep_pairwise v)).1 x hx y hy hxy

theorem zk_le {v x : ℕ} (hx : x ∈ Nat.zeckendorf v) : x ≤ v + 1 := by
  have h1 : Nat.fib x ≤ v := by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) (Nat.fib x)
      (List.mem_map_of_mem (f := Nat.fib) hx)
    rwa [Nat.sum_zeckendorf_fib] at this
  have := Nat.le_fib_add_one x
  omega

/-! ### Ostrowski digits for `a ≡ 1` are Zeckendorf digits -/

/-- Paper: c:zeckendorf-prime-letters ("The Fibonacci recurrence is the golden-ratio Ostrowski
system"): the Ostrowski digit `d_j(v)` for `a ≡ 1` is `1` iff `F_{j+1}` occurs in the
Zeckendorf representation of `v`. -/
theorem zk_digit (v j : ℕ) :
    digit zkA j v = if 1 ≤ j ∧ j + 1 ∈ Nat.zeckendorf v then 1 else 0 := by
  classical
  set Z := Nat.zeckendorf v with hZ
  set d : ℕ → ℕ := fun j => if 1 ≤ j ∧ j + 1 ∈ Z then 1 else 0 with hd
  have hadm : Admissible zkA d := by
    refine ⟨by simp [hd, zkA], fun j hj => ⟨?_, ?_⟩⟩
    · simp only [hd, zkA]
      split_ifs <;> omega
    · intro h1
      simp only [hd] at h1 ⊢
      split_ifs at h1 with hj1
      · split_ifs with hj2
        · exfalso
          have := zk_sep hj1.2 hj2.2 (by omega)
          omega
        · rfl
      · simp [zkA] at h1
  have hsupp : SupportedBelow d (v + 1) := by
    intro j hj
    simp only [hd]
    split_ifs with h
    · have := zk_le h.2
      omega
    · rfl
  have hval : value zkA d (v + 1) = v := by
    unfold value
    have e1 : ∀ j ∈ range (v + 1), d j * q zkA j =
        if j + 1 ∈ Z then Nat.fib (j + 1) else 0 := by
      intro j _
      simp only [hd, zk_q]
      by_cases h : j + 1 ∈ Z
      · have : 1 ≤ j := by have := zk_ge_two h; omega
        simp [h, this]
      · simp [h]
    rw [Finset.sum_congr rfl e1]
    have e2 : ∑ j ∈ range (v + 1), (if j + 1 ∈ Z then Nat.fib (j + 1) else 0) =
        ∑ i ∈ range (v + 2), (if i ∈ Z then Nat.fib i else 0) := by
      rw [Finset.sum_range_succ' (fun i => if i ∈ Z then Nat.fib i else 0) (v + 1)]
      have h0 : (0 : ℕ) ∉ Z := fun h => by have := zk_ge_two h; omega
      simp [h0]
    rw [e2, ← Finset.sum_filter]
    have e3 : (range (v + 2)).filter (· ∈ Z) = Z.toFinset := by
      ext i
      simp only [mem_filter, mem_range, List.mem_toFinset]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by have := zk_le h; omega, h⟩
    rw [e3, List.sum_toFinset _ (zk_nodup v)]
    exact Nat.sum_zeckendorf_fib v
  have huniq := (cost_expansion zk_bounded v).2.2 d (v + 1) hadm hsupp hval
  exact (congrFun huniq j).symm

/-! ### The canonical Ostrowski word is the Zeckendorf word followed by `d_0 = 0` -/

theorem zk_letter_one : digitLetter 1 1 = (1 : Fin 2) := by
  ext; simp [digitLetter]

theorem zk_letter_zero : digitLetter 1 0 = (0 : Fin 2) := by
  ext; simp [digitLetter]

theorem zk_letter_ite (p : Prop) [Decidable p] :
    digitLetter 1 (if p then 1 else 0) = if p then (1 : Fin 2) else 0 := by
  split_ifs
  · exact zk_letter_one
  · exact zk_letter_zero

theorem zk_dropWhile_zeros {l₁ l₂ : List (Fin 2)} (h₁ : ∀ x ∈ l₁, x = 0) {y : Fin 2}
    (hy : y ≠ 0) : (l₁ ++ y :: l₂).dropWhile (fun d => decide (d = 0)) = y :: l₂ := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append]
    rw [List.dropWhile_cons_of_neg]
    simpa using hy
  | cons x l ih =>
    rw [List.cons_append, List.dropWhile_cons_of_pos]
    · exact ih fun z hz => h₁ z (List.mem_cons_of_mem x hz)
    · simpa using h₁ x (List.mem_cons_self)

/-- Paper: c:zeckendorf-prime-letters: for `v ≥ 1` the canonical golden-ratio Ostrowski word
of `v` is the Zeckendorf word of `v` followed by the digit `d_0(v) = 0`. -/
theorem zk_word {v : ℕ} (hv : 0 < v) : cxstmtOstWord zkA 1 v = zeckWord v ++ [0] := by
  classical
  set Z := Nat.zeckendorf v with hZ
  set i := Nat.greatestFib v with hi
  have hZi : Z = i :: Nat.zeckendorf (v - Nat.fib i) := Nat.zeckendorf_of_pos hv
  have hiZ : i ∈ Nat.zeckendorf v := by rw [← hZ, hZi]; exact List.mem_cons_self
  have hi2 : 2 ≤ i := zk_ge_two hiZ
  have hiv : i ≤ v + 1 := zk_le hiZ
  have hmax : ∀ x ∈ Z, x ≤ i := by
    intro x hx
    have h := (List.pairwise_append.1 (zk_rep_pairwise v)).1
    rw [← hZ, hZi, List.pairwise_cons] at h
    rw [hZi, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have := h.1 x hx; omega
  set J := i - 1 with hJ
  have hdJ : digit zkA J v = 1 := by
    rw [zk_digit]
    have : J + 1 = i := by omega
    rw [this]
    simp [hiZ, show 1 ≤ J by omega]
  have hdhi : ∀ j, J < j → digit zkA j v = 0 := by
    intro j hj
    rw [zk_digit]
    split_ifs with h
    · have := hmax _ h.2; omega
    · rfl
  have hd0 : digit zkA 0 v = 0 := by rw [zk_digit]; simp
  -- the Ostrowski word
  have hsplit : (List.range (v + 1)).map (fun j => digitLetter 1 (digit zkA (v - j) v)) =
      (List.range (v - J)).map (fun _ => (0 : Fin 2)) ++
        (List.range (J + 1)).map (fun k => digitLetter 1 (digit zkA (J - k) v)) := by
    have e : v + 1 = (v - J) + (J + 1) := by omega
    rw [e, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range] at hj
      show digitLetter 1 (digit zkA (v - j) v) = 0
      rw [hdhi (v - j) (by omega)]
      exact zk_letter_zero
    · refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range] at hk
      show digitLetter 1 (digit zkA (v - (v - J + k)) v) = digitLetter 1 (digit zkA (J - k) v)
      congr 2
      omega
  have hlow : (List.range (J + 1)).map (fun k => digitLetter 1 (digit zkA (J - k) v)) =
      digitLetter 1 (digit zkA J v) ::
        (List.range J).map (fun k => digitLetter 1 (digit zkA (J - (k + 1)) v)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  have hword : cxstmtOstWord zkA 1 v =
      (List.range (J + 1)).map (fun k => digitLetter 1 (digit zkA (J - k) v)) := by
    unfold cxstmtOstWord
    rw [hsplit, hlow, zk_dropWhile_zeros]
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
    · rw [hdJ, zk_letter_one]
      decide
  -- the Zeckendorf word
  have hzw : zeckWord v = (List.range J).reverse.map
      (fun k => if k + 2 ∈ Z then (1 : Fin 2) else 0) := by
    unfold zeckWord
    rw [← hZ, hZi]
  rw [hword, hzw, List.range_succ, List.map_append, List.map_singleton, Nat.sub_self, hd0,
    zk_letter_zero]
  congr 1
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  simp only [List.length_map, List.length_range] at hk1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_reverse,
    List.getElem_range, zk_digit, zk_letter_ite]
  simp only [List.length_range]
  have e1 : J - 1 - k + 2 = J - k + 1 := by omega
  rw [e1]
  have : 1 ≤ J - k := by omega
  simp only [this, true_and]
  by_cases h : J - k + 1 ∈ Nat.zeckendorf v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem zk_word_zero : cxstmtOstWord zkA 1 0 = [] := by
  unfold cxstmtOstWord
  simp [digit, dBelow, digitLetter]

/-! ### Zeckendorf-automatic sequences are Ostrowski-automatic -/

theorem zk_foldl_pair {S : Type} (δ : Fin 2 → S → S) (w : List (Fin 2)) (s p : S) :
    (w.foldl (fun (sp : S × S) e => (δ e sp.1, sp.1)) (s, p)).1 =
      w.foldl (fun s e => δ e s) s := by
  induction w generalizing s p with
  | nil => rfl
  | cons x w ih => exact ih _ _

theorem zk_foldl_pair_last {S : Type} (δ : Fin 2 → S → S) (w : List (Fin 2)) (s : S) :
    ((w ++ [0]).foldl (fun (sp : S × S) e => (δ e sp.1, sp.1)) (s, s)).2 =
      w.foldl (fun s e => δ e s) s := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact zk_foldl_pair δ w s s

/-- The transition for the low-first reading: the first letter read (the digit `d_0 = 0`) is
skipped. -/
def zkLowδ {S : Type} (δ : Fin 2 → S → S) (s₀ : S) : Fin 2 → Option S → Option S :=
  fun e s => s.elim (some s₀) fun t => some (δ e t)

theorem zk_foldr_opt {S : Type} (δ : Fin 2 → S → S) (s₀ : S) (w : List (Fin 2)) :
    (w ++ [0]).foldr (zkLowδ δ s₀) none = some (w.foldr δ s₀) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.cons_append, List.foldr_cons, ih]
    rfl

/-- A Zeckendorf-automatic sequence is the output of an automaton on the eventually periodic
Ostrowski system `a ≡ 1`. -/
theorem zk_isOst {a : ℕ → ℂ} (ha : IsZeckendorfAutomatic a) : CXStmtIsOst a := by
  obtain ⟨S, _, _, δ, s₀, dir, o, hao⟩ := ha
  refine ⟨zkA, 1, zk_bounded, ⟨1, 0, le_rfl, fun i _ => rfl⟩, ?_⟩
  cases dir with
  | highFirst =>
    refine ⟨S × S, inferInstance, inferInstance, fun e sp => (δ e sp.1, sp.1), (s₀, s₀),
      .highFirst, fun sp => o sp.2, some (a 0), ?_⟩
    funext v
    unfold cxstmtPrescribe
    by_cases hv : v = 0
    · simp [hv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
      unfold cxstmtOstSeq
      rw [zk_word (Nat.pos_of_ne_zero hv), hao v]
      simp only [cxstmtRead]
      rw [zk_foldl_pair_last]
  | lowFirst =>
    refine ⟨Option S, inferInstance, inferInstance, zkLowδ δ s₀, none, .lowFirst,
      fun s => o (s.getD s₀), some (a 0), ?_⟩
    funext v
    unfold cxstmtPrescribe
    by_cases hv : v = 0
    · simp [hv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
      unfold cxstmtOstSeq
      rw [zk_word (Nat.pos_of_ne_zero hv), hao v]
      simp only [cxstmtRead]
      rw [zk_foldr_opt]
      rfl

/-! ### The corollary -/

/-- The letter indicator as a cylinder of width one. -/
def zkPhi (A : ℂ) : (Fin 1 → ℂ) → ℂ := fun u => by classical exact if u 0 = A then 1 else 0

theorem zk_cyl (a : ℕ → ℂ) (A : ℂ) :
    cfprmCyl a (zkPhi A) = fun v => by classical exact if a v = A then (1 : ℂ) else 0 := by
  funext v
  simp [cfprmCyl, zkPhi]

theorem zk_intEval_X (n : ℕ) : intEval Polynomial.X n = n := by
  simp [intEval]

/-- Paper: Corollary `c:zeckendorf-prime-letters`, with the uniform modulus constant in the
fixed-cylinder clause. -/
theorem czeckendorfPrimeLettersUnif_holds : CZeckendorfPrimeLettersUnifStatement := by
  classical
  intro a hz hp
  have hU : CXStmtPartThreeConclUnif a 1 :=
    cfprv_ostThree_of (finiteStatePrimesCase1Unif_holds Barge.weakFiniteness_holds
      Unconditional.grhDirichlet) a (zk_isOst hz)
  have hCyl := hU.1
  have hMeans := hU.2.2
  -- the progression means (c:primitive-means)
  have hmeans : ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl a Φ) M r := by
    obtain ⟨𝒜, _, _, τ, v, κ, hprim, hsub, hav⟩ := hp
    refine hMeans 𝒜 τ hprim (fun l => [κ l]) ⟨v 0, by simp⟩ v hsub ?_
    intro m i hi
    have hlen : (cprimOutPrefix (fun l => [κ l]) v m) = (cprimFactor v 0 m).map κ := by
      unfold cprimOutPrefix
      induction (cprimFactor v 0 m) with
      | nil => rfl
      | cons x l ih => simp [List.flatMap_cons, ih]
    have hi' : i < m := by
      rw [hlen, List.length_map] at hi
      simpa [cprimFactor] using hi
    simp only [hlen, List.getElem_map, cprimFactor, List.getElem_range, zero_add]
    exact hav i
  refine ⟨fun A => ?_, hmeans, hU⟩
  obtain ⟨M₀, hM₀, H⟩ := hCyl
  obtain ⟨C, -, hconst, -, ⟨η, K, hη, hrate⟩, -⟩ := H 1 (zkPhi A)
    (fun u => by unfold zkPhi; split_ifs <;> simp) (hmeans 1 (zkPhi A)) Polynomial.X
    (fun n => ⟨n, by simp⟩) (by rw [Polynomial.natDegree_X]) (fun n _ => by simp)
  have hC0 : cfprmCR (fun v => if a v = A then (1 : ℂ) else 0) Polynomial.X M₀ 1 0 0 = C 0 := by
    have := hconst rfl 0 0
    rw [zk_cyl] at this
    convert this using 3
  have hf : (fun p => cfprmCyl a (zkPhi A) (intEval Polynomial.X p + (0 : ℕ)).toNat) =
      fun p => if a p = A then (1 : ℂ) else 0 := by
    funext p
    rw [zk_intEval_X, Nat.cast_zero, add_zero, Int.toNat_natCast, zk_cyl]
  have hrate' : ∀ X : ℝ, 2 ≤ X →
      ‖cfprmPrimeAvg (fun p => if a p = A then (1 : ℂ) else 0) X -
        cfprmCR (fun v => if a v = A then (1 : ℂ) else 0) Polynomial.X M₀ 1 0 0‖ ≤
          K * X ^ (-η) := by
    intro X hX
    rw [hC0, ← hf]
    exact hrate X hX 0
  refine ⟨M₀, hM₀, ?_, η, K, hη, hrate'⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun X : ℝ => K * X ^ (-η)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hη).const_mul K
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun X => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  exact hrate' X hX

/-- Paper: Corollary `c:zeckendorf-prime-letters`, as stated in `PisotResidues/Statements.lean`. -/
theorem czeckendorfPrimeLetters_holds : CZeckendorfPrimeLettersStatement :=
  czeckendorfPrimeLetters_of_unif czeckendorfPrimeLettersUnif_holds

end GelfondSarnak.PisotResidues
