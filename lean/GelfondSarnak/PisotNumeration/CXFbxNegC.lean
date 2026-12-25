import GelfondSarnak.PisotNumeration.CXFbxNeg
import GelfondSarnak.PisotNumeration.CXFcmNPt

/-!
# The centred path expansion of the negative difference

Paper, proof of Theorem `c:full-automata`, the second term `o T̄_+ (T_− − T̄_−) e_in` of
(c:full-centred), with the negative retained window of c:negative-window:

* `cxfbx_pathSum_append`: nested path sums over concatenated window lists;
* `cxfbx_pos_paths`: the ordinary path expansion of a row at the triple of the positive word;
* `cxfbxNTerm`: the terminal row after the central band (zero when `δ_u` is not injective on the
  image, the half-difference of the transported table `cxfbxGU` otherwise);
* `cxfbx_nDiff_half`: half the negative difference as a centred path sum with this terminal row;
* `cxfbx_neg_centred_paths`: its flat form over the negative centred paths (deep triple, triples
  above the retained window `R`, exit triple, triples below it, triple after the central band).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

theorem cxfbx_pathSum_append (hfin : (caps β).Finite) (ws₁ ws₂ : List (List (Dig β)))
    (Φ : CMatTriple Q → ℂ) (t : CMatTriple Q) :
    cfcmpPathSum Nm hfin (ws₁ ++ ws₂) Φ t =
      cfcmpPathSum Nm hfin ws₁ (cfcmpPathSum Nm hfin ws₂ Φ) t := by
  induction ws₁ generalizing t with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append, cfcmpPathSum, ih]

variable (Q) in
/-- The positive ordinary paths with a general terminal row: start triple and the triples after
the windows. -/
abbrev CXFbxPPath (hfin : (caps β).Finite) (n : ℕ) : Type :=
  (cfcmpTriples (Q := Q) hfin) × (Fin n → (cfcmpTriples (Q := Q) hfin))

/-- The triple sequence of a positive ordinary path. -/
def cxfbxPTr {hfin : (caps β).Finite} {n : ℕ} (A₁ : ℕ) (p : CXFbxPPath Q hfin n) :
    ℕ → CMatTriple Q :=
  cfcmSSeq A₁ (p.1 : CMatTriple Q) fun i => (p.2 i : CMatTriple Q)

open Classical in
/-- Paper: proof of c:full-automata, the ordinary path expansion on the positive word from the
cut `0`: a row `Ψ` at the triple of the word is the sum over the positive ordinary paths of the
start indicator on `[0, A₁W)`, the window indicators `A₁ < r ≤ A₁ + n`, and `Ψ` after the
terminal word. -/
theorem cxfbx_pos_paths [Fact (IsIntegral ℤ β)] (hfin : (caps β).Finite) (Ψ : CMatTriple Q → ℂ)
    (s : Q) (x : ℝ) (A₁ W n : ℕ) (htop : A₁ * W + n * W ≤ cfcmpTop β Q x 0) :
    Ψ (cfcmpStart Nm (cfcmpWord β Q x 0) s) =
      ∑ p : CXFbxPPath Q hfin n,
        (if cfcmpStart Nm (toLetters β (digitsLF β x 0 (A₁ * W))) s = (p.1 : CMatTriple Q)
          then (1 : ℂ) else 0) *
        (∏ r ∈ Ioc A₁ (A₁ + n),
          cfcmSInd Nm (cxfbxPTr A₁ p) r (cmatLetters β (clocWord β x (r * W) W))) *
        Ψ (cfcmpStep Nm (cxfbxPTr A₁ p (A₁ + n))
          (toLetters β (digitsLF β x ((A₁ + n) * W) (cfcmpTop β Q x 0 - (A₁ + n) * W)))) := by
  classical
  set wtop := toLetters β (digitsLF β x (A₁ * W + n * W) (cfcmpTop β Q x 0 - (A₁ * W + n * W)))
    with hwtop
  set g : Fin n → List (Dig β) := fun i => toLetters β (digitsLF β x (A₁ * W + i * W) W) with hg
  set Ψ' : CMatTriple Q → ℂ := fun t => Ψ (cfcmpStep Nm t wtop) with hΨ'
  have hst := cfcmp_start_mem (Nm := Nm) hfin (toLetters β (digitsLF β x 0 (A₁ * W - 0))) s
  rw [cfcmS_word_split_ord (Q := Q) x 0 (A₁ * W) W n (Nat.zero_le _) htop, ← hwtop,
    cfcmS_range_map, cxfbx_start_append, cfcmp_step_append]
  change Ψ' _ = _
  rw [← cfcmp_pathSum_eq (Nm := Nm) hfin (List.ofFn g) Ψ' hst, cfcmp_pathSum_flat hfin,
    cfcmS_insert_flat _ _ hst]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun π _ => ?_
  set tr := cxfbxPTr (hfin := hfin) A₁ (t₀, π) with htr
  have h0 : tr A₁ = t₀ := cfcmS_seq_zero _ _ _
  have hl : ∀ i : Fin n, tr (A₁ + 1 + i) = π i := cfcmS_seq_succ _ _ _
  have hG : ∀ a, cmatLetters β (clocWord β x ((a + 1) * W) W) =
      toLetters β (digitsLF β x (a * W) W) := cfcmS_G_eq _ W
  have hc1 := cfcmS_chain_eq (Nm := Nm) tr A₁ (t₀ : CMatTriple Q) (fun i => (π i : CMatTriple Q))
    g (fun r => cmatLetters β (clocWord β x (r * W) W)) h0 hl (fun i => by
      show _ = cmatLetters β (clocWord β x ((A₁ + 1 + (i : ℕ)) * W) W)
      rw [show A₁ + 1 + (i : ℕ) = (A₁ + i) + 1 by omega, hG, add_mul])
  have hl1 := cfcmS_last_eq tr A₁ (t₀ : CMatTriple Q) (fun i => (π i : CMatTriple Q)) h0 hl
  rw [hc1, hl1, Nat.sub_zero, show (A₁ + n) * W = A₁ * W + n * W by ring]
  ring

section NegCentred

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

variable (M) in
/-- The transported table `L ↦ o((δ_u|_U)^{-1}(L)(rad(T s₀)), C)` at an image `U` and an entry
state `C`. -/
def cxfbxGU (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (T : S → S)
    (U : Finset (S → S)) (C : ℝ) (L : S → S) : ℂ :=
  o ((cxfcmBack (lowFirst M) U (cxfcmClose FrN (Nat.succ_pos _)) L) (rad (T M.initial))) C

open Classical in
/-- The terminal row of a negative centred path after the central band: `0` if `δ_u` is not
injective on the image of the triple, else the terminal row through the closing path `u` of the
transported table. -/
def cxfbxNTerm (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (T : S → S)
    (C : ℝ) (p : Prop) (t : CMatTriple (S → S)) : ℂ :=
  if Set.InjOn ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _))) (t.U : Set (S → S)) then
    cfcmpTerm FrN (cxfcmClose FrN (Nat.succ_pos _)) (cxfbxGU M FrN rad o T t.U C) p t
  else 0

open Classical in
theorem cxfbx_nTerm_norm (FrN : PisotFrame (lowFirst M) β) (rad : S → S) {o : S → ℝ → ℂ}
    (ho : ∀ s x, ‖o s x‖ ≤ 1) (T : S → S) (C : ℝ) (p : Prop) (t : CMatTriple (S → S)) :
    ‖cxfbxNTerm FrN rad o T C p t‖ ≤ 1 := by
  unfold cxfbxNTerm
  split_ifs
  · unfold cfcmpTerm
    split_ifs
    · rw [norm_mul]
      have := ho ((cxfcmBack (lowFirst M) t.U (cxfcmClose FrN (Nat.succ_pos _))
        ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u)) (rad (T M.initial))) C
      unfold cxfbxGU
      norm_num
      linarith
    · rw [norm_mul]
      have h1 := ho ((cxfcmBack (lowFirst M) t.U (cxfcmClose FrN (Nat.succ_pos _))
        ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u)) (rad (T M.initial))) C
      have h2 := FrN.norm_orbitAvg_le ((lowFirst M).image t.U (cxfcmClose FrN (Nat.succ_pos _)))
        (cxfbxGU M FrN rad o T t.U C) (fun L => ho _ _)
        ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u)
      unfold cxfbxGU at h2 ⊢
      have h3 := norm_sub_le
        (o ((cxfcmBack (lowFirst M) t.U (cxfcmClose FrN (Nat.succ_pos _))
          ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u)) (rad (T M.initial))) C)
        (FrN.orbitAvg ((lowFirst M).image t.U (cxfcmClose FrN (Nat.succ_pos _)))
          (fun L => o ((cxfcmBack (lowFirst M) t.U (cxfcmClose FrN (Nat.succ_pos _)) L)
            (rad (T M.initial))) C) ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u))
      norm_num
      linarith
  · simp

open Classical in
/-- Paper: proof of c:full-automata, "(c:full-centred)": half the negative difference is the
centred path sum through the retained window `w` of the splitting `w_pre w ws` of the negative
word, with the terminal row `cxfbxNTerm` after `ws` (in both cases of the injectivity of `δ_u`
on the negative image). -/
theorem cxfbx_nDiff_half [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (FrN : PisotFrame (lowFirst M) β) (hfin : (caps β).Finite) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) (T : S → S) {wpre w : List (Dig β)} (ws : List (List (Dig β)))
    (hsplit : cxfcmNegLF β v = wpre ++ w ++ ws.flatten) :
    (1 / 2 : ℂ) * cxfcmNDiff FrN rad o v T =
      ∑ t' ∈ cfcmpTriples (Q := S → S) hfin,
        (cmatEntryVal FrN ⟨cfcmpStart (lowFirst M) wpre id, t', true⟩ w : ℂ) *
          cfcmpPathSum (lowFirst M) hfin ws
            (cxfbxNTerm FrN rad o T (ccharEntryState β (v : ℝ)) (CMatMinImage FrN t'.U)) t' := by
  have key : ∀ t' : CMatTriple (S → S),
      (cmatEntryVal FrN ⟨cfcmpStart (lowFirst M) wpre id, t', true⟩ w : ℂ) ≠ 0 →
      (cfcmpStep (lowFirst M) t' ws.flatten).U =
        (lowFirst M).image Finset.univ (cxfcmNegLF β v) := by
    intro t' he
    have hU : (lowFirst M).image (cfcmpStart (lowFirst M) wpre id).U w = t'.U := by
      by_contra hc
      apply he
      simp only [cmatEntryVal]
      rw [ite_eq_right fun h => hc h.2]
      simp
    simp only [cfcmpStep]
    rw [← hU, hsplit]
    simp only [cfcmpStart, Automaton.image_append]
  by_cases hinj : Set.InjOn ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)))
      (((lowFirst M).image Finset.univ (cxfcmNegLF β v) : Finset (S → S)) : Set (S → S))
  · rw [cxfcm_nDiff_paths hP FrN hfin rad o v T hinj (wpre := wpre) (w := w) ws
      (wtop := cxfcmClose FrN (Nat.succ_pos _)) (by rw [hsplit]; simp only [List.append_assoc]),
      ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    by_cases he : (cmatEntryVal FrN ⟨cfcmpStart (lowFirst M) wpre id, t', true⟩ w : ℂ) = 0
    · rw [he, zero_mul, zero_mul]
    congr 1
    rw [cfcmp_pathSum_eq hfin ws _ ht', cfcmp_pathSum_eq hfin ws _ ht']
    unfold cxfbxNTerm
    rw [key t' he, if_pos hinj]
    rfl
  · rw [cxfcm_nDiff_of_not_inj FrN rad o v T hinj, mul_zero]
    symm
    refine Finset.sum_eq_zero fun t' ht' => ?_
    by_cases he : (cmatEntryVal FrN ⟨cfcmpStart (lowFirst M) wpre id, t', true⟩ w : ℂ) = 0
    · rw [he, zero_mul]
    rw [cfcmp_pathSum_eq hfin ws _ ht']
    unfold cxfbxNTerm
    rw [key t' he, if_neg hinj, mul_zero]

end NegCentred

end GelfondSarnak.PisotNumeration
