import GelfondSarnak.PisotNumeration.CFCmpAlg
import GelfondSarnak.PisotNumeration.CFCmpDecomp
import GelfondSarnak.PisotNumeration.CFLocStatement

/-!
# The path expansion of one copy (word level)

Paper, proof of Proposition `c:finite-state-comparison` ("Divide the difference by two. [...]
Expand paths over triples at the window cuts"). For the windows `[(r−1)W, rW)`, `A₁ < r ≤ J_t`,
above the central word `[L, A₁W)` and below the frozen high word from `J_t W`:

* `cfcmS_half_centred_paths`: `½ (F_L − F̄_L^{orb})(v)` is the sum over the finitely many
  centred paths (`CFCmSCPath`: start triple, triples below the retained window `r₀`, exit triple,
  triples above it, table point) of the path values `cfcmSCVal` (start indicator, table point,
  ordinary step indicators `cfcmSInd`, the centred entry on `r₀`, the terminal row);
* `cfcmS_half_ord_paths`: the fully ordinary expansion (`CFCmSOPath`, `cfcmSOVal`).

The triples along a path are indexed by the window number (`cfcmSTrC`, `cfcmSSeq`), so that the
path values factor over the windows (`cfcmS_chain_eq`).
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.PisotNumeration
open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

theorem cfcmS_Ioc_prod_range {M : Type} [CommMonoid M] (f : ℕ → M) (a n : ℕ) :
    ∏ r ∈ Ioc a (a + n), f r = ∏ i ∈ range n, f (a + 1 + i) := by
  have h : Ioc a (a + n) = Ico (a + 1) (a + n + 1) := by
    ext r; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [h, Finset.prod_Ico_eq_prod_range]
  have : a + n + 1 - (a + 1) = n := by omega
  rw [this]

theorem cfcmS_range_map {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

open Classical in
/-- The step indicator of the window `r` along a triple sequence `tr` on the letters `w`. -/
def cfcmSInd (Nm : Automaton (⌊β⌋₊ + 1) Q) (tr : ℕ → CMatTriple Q) (r : ℕ)
    (w : List (Dig β)) : ℂ :=
  if cfcmpStep Nm (tr (r - 1)) w = tr r then 1 else 0

omit [Fintype Q] in
theorem cfcmS_ind_norm (tr : ℕ → CMatTriple Q) (r : ℕ) (w : List (Dig β)) :
    ‖cfcmSInd Nm tr r w‖ ≤ 1 := by
  unfold cfcmSInd; split_ifs <;> simp

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_cons_eq (tr : ℕ → CMatTriple Q) (a : ℕ) {n : ℕ} (t : CMatTriple Q)
    (π : Fin n → CMatTriple Q) (h0 : tr a = t) (hπ : ∀ i : Fin n, tr (a + 1 + i) = π i) :
    ∀ j : Fin (n + 1), (Fin.cons t π : Fin (n + 1) → CMatTriple Q) j = tr (a + j) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [h0]
  · rw [Fin.cons_succ, ← hπ i, Fin.val_succ]; congr 1; omega

omit [Fintype Q] in
theorem cfcmS_chain_eq (tr : ℕ → CMatTriple Q) (a : ℕ) {n : ℕ} (t : CMatTriple Q)
    (π : Fin n → CMatTriple Q) (g : Fin n → List (Dig β)) (G : ℕ → List (Dig β))
    (h0 : tr a = t) (hπ : ∀ i : Fin n, tr (a + 1 + i) = π i)
    (hg : ∀ i : Fin n, g i = G (a + 1 + i)) :
    cfcmpChain Nm t g π = ∏ r ∈ Ioc a (a + n), cfcmSInd Nm tr r (G r) := by
  classical
  have hk := cfcmS_cons_eq tr a t π h0 hπ
  rw [cfcmS_Ioc_prod_range, ← Fin.prod_univ_eq_prod_range]
  unfold cfcmpChain
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hk, Fin.val_castSucc, hg i, ← hπ i]
  unfold cfcmSInd
  have e1 : (a + 1 + (i : ℕ)) - 1 = a + i := by omega
  rw [e1]

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_last_eq (tr : ℕ → CMatTriple Q) (a : ℕ) {n : ℕ} (t : CMatTriple Q)
    (π : Fin n → CMatTriple Q) (h0 : tr a = t) (hπ : ∀ i : Fin n, tr (a + 1 + i) = π i) :
    cfcmpLast t π = tr (a + n) := by
  unfold cfcmpLast
  rw [cfcmS_cons_eq tr a t π h0 hπ]
  simp

/-- The triple sequence `t, π₀, π₁, …` started at the index `a` (constant after its end). -/
def cfcmSSeq (a : ℕ) {n : ℕ} (t : CMatTriple Q) (π : Fin n → CMatTriple Q) (r : ℕ) :
    CMatTriple Q :=
  (Fin.cons t π : Fin (n + 1) → CMatTriple Q) ⟨min (r - a) n, by omega⟩

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_seq_zero (a : ℕ) {n : ℕ} (t : CMatTriple Q) (π : Fin n → CMatTriple Q) :
    cfcmSSeq a t π a = t := by
  unfold cfcmSSeq
  have : (⟨min (a - a) n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
  rw [this, Fin.cons_zero]

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_seq_succ (a : ℕ) {n : ℕ} (t : CMatTriple Q) (π : Fin n → CMatTriple Q)
    (i : Fin n) : cfcmSSeq a t π (a + 1 + i) = π i := by
  unfold cfcmSSeq
  have : (⟨min (a + 1 + i - a) n, by omega⟩ : Fin (n + 1)) = i.succ :=
    Fin.ext (by simp only [Fin.val_succ]; omega)
  rw [this, Fin.cons_succ]

/-- The triple sequence of a centred path: `t₀, πl` from `A₁` below `r₀`, `t', πh` from `r₀`. -/
def cfcmSTrC (A₁ r₀ : ℕ) {i₀ m' : ℕ} (t₀ : CMatTriple Q) (πl : Fin i₀ → CMatTriple Q)
    (t' : CMatTriple Q) (πh : Fin m' → CMatTriple Q) (r : ℕ) : CMatTriple Q :=
  if r < r₀ then cfcmSSeq A₁ t₀ πl r else cfcmSSeq r₀ t' πh r


omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_trC_A (A₁ r₀ : ℕ) {i₀ m' : ℕ} (t₀ : CMatTriple Q) (πl : Fin i₀ → CMatTriple Q)
    (t' : CMatTriple Q) (πh : Fin m' → CMatTriple Q) (h : A₁ < r₀) :
    cfcmSTrC A₁ r₀ t₀ πl t' πh A₁ = t₀ := by
  unfold cfcmSTrC; rw [ite_eq_left h, cfcmS_seq_zero]

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_trC_l (A₁ r₀ : ℕ) {i₀ m' : ℕ} (t₀ : CMatTriple Q) (πl : Fin i₀ → CMatTriple Q)
    (t' : CMatTriple Q) (πh : Fin m' → CMatTriple Q) (h : A₁ + i₀ + 1 = r₀) (i : Fin i₀) :
    cfcmSTrC A₁ r₀ t₀ πl t' πh (A₁ + 1 + i) = πl i := by
  unfold cfcmSTrC; rw [ite_eq_left (by omega), cfcmS_seq_succ]

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_trC_r (A₁ r₀ : ℕ) {i₀ m' : ℕ} (t₀ : CMatTriple Q) (πl : Fin i₀ → CMatTriple Q)
    (t' : CMatTriple Q) (πh : Fin m' → CMatTriple Q) :
    cfcmSTrC A₁ r₀ t₀ πl t' πh r₀ = t' := by
  unfold cfcmSTrC; rw [ite_eq_right (lt_irrefl _), cfcmS_seq_zero]

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_trC_h (A₁ r₀ : ℕ) {i₀ m' : ℕ} (t₀ : CMatTriple Q) (πl : Fin i₀ → CMatTriple Q)
    (t' : CMatTriple Q) (πh : Fin m' → CMatTriple Q) (i : Fin m') :
    cfcmSTrC A₁ r₀ t₀ πl t' πh (r₀ + 1 + i) = πh i := by
  unfold cfcmSTrC; rw [ite_eq_right (by omega), cfcmS_seq_succ]

open Classical in
theorem cfcmS_insert {hfin : (caps β).Finite} (F : CMatTriple Q → ℂ) {s : CMatTriple Q}
    (hs : s ∈ cfcmpTriples (Q := Q) hfin) :
    F s = ∑ t : (cfcmpTriples (Q := Q) hfin), (if s = (t : CMatTriple Q) then (1 : ℂ) else 0) *
      F t := by
  rw [Finset.sum_coe_sort (cfcmpTriples hfin) (fun t => (if s = t then (1 : ℂ) else 0) * F t)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left hs]

open Classical in
theorem cfcmS_insert_flat {hfin : (caps β).Finite} {n : ℕ} (g : Fin n → List (Dig β))
    (Φ : CMatTriple Q → ℂ) {s : CMatTriple Q} (hs : s ∈ cfcmpTriples (Q := Q) hfin) :
    ∑ π : Fin n → (cfcmpTriples (Q := Q) hfin), cfcmpChain Nm s g (fun i => (π i : CMatTriple Q)) *
        Φ (cfcmpLast s fun i => (π i : CMatTriple Q)) =
      ∑ t : (cfcmpTriples (Q := Q) hfin), (if s = (t : CMatTriple Q) then (1 : ℂ) else 0) *
        ∑ π : Fin n → (cfcmpTriples (Q := Q) hfin),
          cfcmpChain Nm t g (fun i => (π i : CMatTriple Q)) *
            Φ (cfcmpLast (t : CMatTriple Q) fun i => (π i : CMatTriple Q)) :=
  cfcmS_insert (fun t => ∑ π : Fin n → (cfcmpTriples (Q := Q) hfin),
    cfcmpChain Nm t g (fun i => (π i : CMatTriple Q)) *
      Φ (cfcmpLast t fun i => (π i : CMatTriple Q))) hs

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmS_G_eq [Fact (IsIntegral ℤ β)] (x : ℝ) (W a : ℕ) :
    cmatLetters β (clocWord β x ((a + 1) * W) W) = toLetters β (digitsLF β x (a * W) W) := by
  rw [cfcmp_cmatLetters_clocWord x (by nlinarith)]
  congr 2
  rw [add_mul, one_mul, Nat.add_sub_cancel]

variable (Q) in
/-- The centred paths: start triple, triples below the retained window, exit triple, triples
above it, and the point of the table. -/
abbrev CFCmSCPath (hfin : (caps β).Finite) (i₀ m' : ℕ) : Type :=
  (cfcmpTriples (Q := Q) hfin) × (Fin i₀ → (cfcmpTriples (Q := Q) hfin)) ×
    (cfcmpTriples (Q := Q) hfin) × (Fin m' → (cfcmpTriples (Q := Q) hfin)) × Q

/-- The triple sequence of a centred path. -/
def cfcmSCTr {hfin : (caps β).Finite} {i₀ m' : ℕ} (A₁ r₀ : ℕ) (p : CFCmSCPath Q hfin i₀ m') :
    ℕ → CMatTriple Q :=
  cfcmSTrC A₁ r₀ (p.1 : CMatTriple Q) (fun i => (p.2.1 i : CMatTriple Q))
    (p.2.2.1 : CMatTriple Q) (fun i => (p.2.2.2.1 i : CMatTriple Q))

variable [Fact (IsIntegral ℤ β)]

open Classical in
/-- The value of a centred path at `v` (word level): the start indicator, the table point, the
ordinary windows `A₁ < r < r₀`, the centred entry on `r₀`, the ordinary windows `r₀ < r ≤ J_t`
and the terminal row above `J_t W`. -/
def cfcmSCVal (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β) (c : Fld β) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) (W A₁ r₀ Jt : ℕ)
    (tr : ℕ → CMatTriple Q) (q : Q) : ℂ :=
  (if cfcmpStart Nm (toLetters β (digitsLF β (v / (c : ℝ)) L (A₁ * W - L)))
      (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)) = tr A₁ then 1 else 0) *
    R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v) q *
    (∏ r ∈ Ioc A₁ (r₀ - 1),
      cfcmSInd Nm tr r (cmatLetters β (clocWord β (v / (c : ℝ)) (r * W) W))) *
    (cmatEntryVal Fr ⟨tr (r₀ - 1), tr r₀, true⟩
      (cmatLetters β (clocWord β (v / (c : ℝ)) (r₀ * W) W)) : ℂ) *
    (∏ r ∈ Ioc r₀ Jt, cfcmSInd Nm tr r (cmatLetters β (clocWord β (v / (c : ℝ)) (r * W) W))) *
    cfcmpTerm Fr (toLetters β (digitsLF β (v / (c : ℝ)) (Jt * W)
        (cfcmpTop β Q (v / (c : ℝ)) L - Jt * W)))
      (cfcmpPt q) (CMatMinImage Fr (tr r₀).U) (tr Jt)

/-- Paper: proof of c:finite-state-comparison ("Expand paths over triples at the window
cuts"): `½ (F_L − F̄_L^{orb})(v)` is the sum over the centred paths with the retained window
`r₀` (windows `[(r−1)W, rW)`, `A₁ < r ≤ J_t`, above the central word `[L, A₁W)`). -/
theorem cfcmS_half_centred_paths (hP : IsPisot β) (c : Fld β) (Fr : PisotFrame Nm β)
    (hfin : (caps β).Finite) {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ)
    (hv : 0 ≤ v / (c : ℝ)) (A₁ W r₀ Jt : ℕ) (hA : A₁ < r₀) (hr : r₀ ≤ Jt) (hLA : L ≤ A₁ * W)
    (htop : Jt * W ≤ cfcmpTop β Q (v / (c : ℝ)) L) :
    (1 / 2 : ℂ) * cfcmpDiff c Fr R τ D₁ L v =
      ∑ p : CFCmSCPath Q hfin (r₀ - A₁ - 1) (Jt - r₀),
        cfcmSCVal Nm Fr c R τ D₁ L v W A₁ r₀ Jt (cfcmSCTr A₁ r₀ p) p.2.2.2.2 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = r₀ - A₁ - 1 := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = Jt - r₀ := ⟨_, rfl⟩
  rw [← hi₀, ← hm']
  have hr₀ : r₀ = A₁ + i₀ + 1 := by omega
  have hJt : Jt = r₀ + m' := by omega
  subst hJt
  subst hr₀
  have hsplit : A₁ * W + (i₀ + 1 + m') * W ≤ cfcmpTop β Q (v / (c : ℝ)) L := by
    have : (A₁ + i₀ + 1 + m') * W = A₁ * W + (i₀ + 1 + m') * W := by ring
    omega
  rw [cfcmp_half_diff_eq hP c Fr hfin R τ D₁ L v hv (A₁ * W) W (i₀ + 1 + m') i₀ hLA (by omega)
    hsplit]
  have hm : i₀ + 1 + m' - i₀ - 1 = m' := by omega
  rw [hm, cfcmS_range_map, cfcmS_range_map, cfcmp_pathSum_flat hfin]
  rw [cfcmS_insert_flat _ _ (cfcmp_start_mem hfin _ _)]
  simp only [cfcmpRetained, ← Finset.sum_coe_sort (cfcmpTriples hfin), cfcmp_pathSum_flat hfin,
    cfcmp_term_sum Fr _ (R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)), Finset.mul_sum,
    Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun t₀ => Fintype.sum_congr _ _ fun πl => Fintype.sum_congr _ _
    fun t' => Fintype.sum_congr _ _ fun πh => Fintype.sum_congr _ _ fun q => ?_
  set tr := cfcmSCTr A₁ (A₁ + i₀ + 1) (t₀, πl, t', πh, q) with htr
  have h0 : tr A₁ = t₀ := cfcmS_trC_A _ _ _ _ _ _ (by omega)
  have hl : ∀ i : Fin i₀, tr (A₁ + 1 + i) = πl i := cfcmS_trC_l _ _ _ _ _ _ rfl
  have hr : tr (A₁ + i₀ + 1) = t' := cfcmS_trC_r _ _ _ _ _ _
  have hh : ∀ i : Fin m', tr (A₁ + i₀ + 1 + 1 + i) = πh i := cfcmS_trC_h _ _ _ _ _ _
  have hG : ∀ a, cmatLetters β (clocWord β (v / (c : ℝ)) ((a + 1) * W) W) =
      toLetters β (digitsLF β (v / (c : ℝ)) (a * W) W) := cfcmS_G_eq _ W
  have hc1 := cfcmS_chain_eq (Nm := Nm) tr A₁ (t₀ : CMatTriple Q) (fun i => (πl i : CMatTriple Q))
    (fun i => toLetters β (digitsLF β (v / (c : ℝ)) (A₁ * W + i * W) W))
    (fun r => cmatLetters β (clocWord β (v / (c : ℝ)) (r * W) W)) h0 hl (fun i => by
      show _ = cmatLetters β (clocWord β (v / (c : ℝ)) ((A₁ + 1 + (i : ℕ)) * W) W)
      rw [show A₁ + 1 + (i : ℕ) = (A₁ + i) + 1 by omega, hG, add_mul])
  have hl1 := cfcmS_last_eq tr A₁ (t₀ : CMatTriple Q) (fun i => (πl i : CMatTriple Q)) h0 hl
  have hc2 := cfcmS_chain_eq (Nm := Nm) tr (A₁ + i₀ + 1) (t' : CMatTriple Q)
    (fun i => (πh i : CMatTriple Q))
    (fun i => toLetters β (digitsLF β (v / (c : ℝ)) (A₁ * W + (i₀ + 1) * W + i * W) W))
    (fun r => cmatLetters β (clocWord β (v / (c : ℝ)) (r * W) W)) hr hh (fun i => by
      show _ = cmatLetters β (clocWord β (v / (c : ℝ)) ((A₁ + i₀ + 1 + 1 + (i : ℕ)) * W) W)
      rw [show A₁ + i₀ + 1 + 1 + (i : ℕ) = (A₁ + i₀ + 1 + i) + 1 by omega, hG]
      congr 2; ring)
  have hl2 := cfcmS_last_eq tr (A₁ + i₀ + 1) (t' : CMatTriple Q) (fun i => (πh i : CMatTriple Q))
    hr hh
  unfold cfcmSCVal
  rw [h0, show A₁ + i₀ + 1 - 1 = A₁ + i₀ by omega, ← hc1, ← hl1, hr, ← hc2, ← hl2, hG (A₁ + i₀),
    show (A₁ + i₀ + 1 + m') * W = A₁ * W + (i₀ + 1 + m') * W by ring,
    show (A₁ + i₀) * W = A₁ * W + i₀ * W by ring]
  ring


omit [DecidableEq Q] [Fact (IsIntegral ℤ β)] in
/-- The word of `F_L` split at the central cut `A`, the windows `[A + iW, A + (i+1)W)`, `i < n`,
and the frozen high word above `A + nW`. -/
theorem cfcmS_word_split_ord (x : ℝ) (L A W n : ℕ) (hLA : L ≤ A)
    (htop : A + n * W ≤ cfcmpTop β Q x L) :
    cfcmpWord β Q x L = toLetters β (digitsLF β x L (A - L)) ++
      (((List.range n).map fun i => toLetters β (digitsLF β x (A + i * W) W)).flatten ++
        toLetters β (digitsLF β x (A + n * W) (cfcmpTop β Q x L - (A + n * W)))) := by
  rw [cfcmp_windows_flatten]
  unfold cfcmpWord
  simp only [← toLetters_append]
  congr 1
  generalize cfcmpTop β Q x L = T at htop ⊢
  generalize n * W = P at htop ⊢
  rw [show T - L = (A - L) + (P + (T - (A + P))) by omega, digitsLF_add, digitsLF_add]
  simp only [show L + (A - L) = A by omega]

variable (Q) in
/-- The ordinary paths: start triple, the triples after the windows, and the point of the
table. -/
abbrev CFCmSOPath (hfin : (caps β).Finite) (n : ℕ) : Type :=
  (cfcmpTriples (Q := Q) hfin) × (Fin n → (cfcmpTriples (Q := Q) hfin)) × Q

/-- The triple sequence of an ordinary path. -/
def cfcmSOTr {hfin : (caps β).Finite} {n : ℕ} (A₁ : ℕ) (p : CFCmSOPath Q hfin n) :
    ℕ → CMatTriple Q :=
  cfcmSSeq A₁ (p.1 : CMatTriple Q) (fun i => (p.2.1 i : CMatTriple Q))

open Classical in
/-- The value of an ordinary path at `v` (word level): the start indicator, the table point, the
ordinary windows `A₁ < r ≤ J_t` and the terminal half-difference above `J_t W`. -/
def cfcmSOVal (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β) (c : Fld β) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) (W A₁ Jt : ℕ)
    (tr : ℕ → CMatTriple Q) (q : Q) : ℂ :=
  (if cfcmpStart Nm (toLetters β (digitsLF β (v / (c : ℝ)) L (A₁ * W - L)))
      (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)) = tr A₁ then 1 else 0) *
    R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v) q *
    (∏ r ∈ Ioc A₁ Jt, cfcmSInd Nm tr r (cmatLetters β (clocWord β (v / (c : ℝ)) (r * W) W))) *
    cfcmpTerm Fr (toLetters β (digitsLF β (v / (c : ℝ)) (Jt * W)
        (cfcmpTop β Q (v / (c : ℝ)) L - Jt * W))) (cfcmpPt q) False (tr Jt)

/-- Paper: proof of c:finite-state-comparison, the fully ordinary expansion of
`½ (F_L − F̄_L^{orb})(v)` over the windows `A₁ < r ≤ J_t` (used in the group without the
retained window). -/
theorem cfcmS_half_ord_paths (c : Fld β) (Fr : PisotFrame Nm β) (hfin : (caps β).Finite)
    {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) (A₁ W Jt : ℕ)
    (hA : A₁ ≤ Jt) (hLA : L ≤ A₁ * W) (htop : Jt * W ≤ cfcmpTop β Q (v / (c : ℝ)) L) :
    (1 / 2 : ℂ) * cfcmpDiff c Fr R τ D₁ L v =
      ∑ p : CFCmSOPath Q hfin (Jt - A₁),
        cfcmSOVal Nm Fr c R τ D₁ L v W A₁ Jt (cfcmSOTr A₁ p) p.2.2 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = Jt - A₁ := ⟨_, rfl⟩
  rw [← hn]
  have hJt : Jt = A₁ + n := by omega
  subst hJt
  have hsplit : A₁ * W + n * W ≤ cfcmpTop β Q (v / (c : ℝ)) L := by
    have : (A₁ + n) * W = A₁ * W + n * W := by ring
    omega
  unfold cfcmpDiff cfcmpF cfcmpOrb
  rw [cfcmS_word_split_ord (Q := Q) (v / (c : ℝ)) L (A₁ * W) W n hLA hsplit,
    cfcmp_half_ord_eq Fr hfin, cfcmS_range_map, cfcmp_pathSum_flat hfin,
    cfcmS_insert_flat _ _ (cfcmp_start_mem hfin _ _)]
  simp only [cfcmp_term_sum Fr _ (R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)),
    Finset.mul_sum, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun t₀ => Fintype.sum_congr _ _ fun π => Fintype.sum_congr _ _
    fun q => ?_
  set tr := cfcmSOTr A₁ (t₀, π, q) with htr
  have h0 : tr A₁ = t₀ := cfcmS_seq_zero _ _ _
  have hl : ∀ i : Fin n, tr (A₁ + 1 + i) = π i := cfcmS_seq_succ _ _ _
  have hG : ∀ a, cmatLetters β (clocWord β (v / (c : ℝ)) ((a + 1) * W) W) =
      toLetters β (digitsLF β (v / (c : ℝ)) (a * W) W) := cfcmS_G_eq _ W
  have hc1 := cfcmS_chain_eq (Nm := Nm) tr A₁ (t₀ : CMatTriple Q) (fun i => (π i : CMatTriple Q))
    (fun i => toLetters β (digitsLF β (v / (c : ℝ)) (A₁ * W + i * W) W))
    (fun r => cmatLetters β (clocWord β (v / (c : ℝ)) (r * W) W)) h0 hl (fun i => by
      show _ = cmatLetters β (clocWord β (v / (c : ℝ)) ((A₁ + 1 + (i : ℕ)) * W) W)
      rw [show A₁ + 1 + (i : ℕ) = (A₁ + i) + 1 by omega, hG, add_mul])
  have hl1 := cfcmS_last_eq tr A₁ (t₀ : CMatTriple Q) (fun i => (π i : CMatTriple Q)) h0 hl
  unfold cfcmSOVal
  rw [h0, ← hc1, ← hl1, show (A₁ + n) * W = A₁ * W + n * W by ring]
  ring

end GelfondSarnak.PisotNumeration
