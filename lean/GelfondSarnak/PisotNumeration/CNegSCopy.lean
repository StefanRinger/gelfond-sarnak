import GelfondSarnak.PisotNumeration.CNegSGrid

/-!
# Case (B) sampling: one copy of the summand

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), the integrand. For an integer
argument `v ≥ 0` whose entry index is at least `J_- W`, the full preperiod score splits as

`z_λ(v) = (lower: [0, HW) and [−H_- W, 0)) + (positive upper words [HW, J_t W))
  + (terminal digits ≥ J_t W) + (negative upper words [−J_- W, −H_- W)) + Φ(r_{−J_- W}(v))`

(`cnegS_score_split`), and on good grid cells the product of the lower value, the positive and
negative grid functions and the terminal character of one copy is `e(ϑ z_λ(v))`
(`cnegS_copy_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The full preperiod score of a real argument:
`z_+(x) + ∑_{i < j(x)} e_{−i−1}(x) + λ(C(x))`. -/
def cnegSScoreR (lam : ℝ → ℤ) (x : ℝ) : ℤ :=
  (posDigitSum β x : ℤ) + (∑ i ∈ range (ccharEntryIndex β x), (ccharNegDigit β x i : ℤ)) +
    lam (ccharEntryState β x)

omit [Fact (IsIntegral ℤ β)] in
theorem cnegS_score_eq (lam : ℝ → ℤ) {v : ℤ} (hv : 0 ≤ v) :
    ccharPreperiodScore β lam v = cnegSScoreR β lam (v : ℝ) := by
  unfold ccharPreperiodScore cnegSScoreR
  rw [if_pos hv]

/-- Paper: c:arithmetic-sampling, case (B): the split of the full preperiod score. -/
theorem cnegS_score_split (hP : IsPisot β) (hd : 2 ≤ dimP β) (lam : ℝ → ℤ) {v : ℤ}
    (hv : 0 ≤ v) {H Jt Hm Jm W : ℕ} (hHJ : H ≤ Jt) (hHm : Hm ≤ Jm)
    (hent : Jm * W ≤ ccharEntryIndex β (v : ℝ)) :
    (cnegSScoreR β lam (v : ℝ) : ℝ) =
      (((∑ l ∈ range (H * W), digitAt β (v : ℝ) l : ℕ) : ℝ) +
        ((∑ l ∈ range (Hm * W), ccharNegDigit β (v : ℝ) l : ℕ) : ℝ)) +
      ((∑ l ∈ Ico (H * W) (Jt * W), digitAt β (v : ℝ) l : ℕ) : ℝ) +
      (csmp4Term β (v : ℝ) (Jt * W) : ℝ) +
      ((∑ l ∈ Ico (Hm * W) (Jm * W), ccharNegDigit β (v : ℝ) l : ℕ) : ℝ) +
      (cnegSDeep β lam (ccharRemNeg β (v : ℝ) (Jm * W)) : ℝ) := by
  have hβ : 1 < β := hP.2.1
  have h1 := cnegS_entry_deep hP hd hv lam hent
  have h2 := csmp4_posDigitSum_split hβ (v : ℝ) (Nat.mul_le_mul_right W hHJ)
  have h3 : (∑ i ∈ range (Jm * W), (ccharNegDigit β (v : ℝ) i : ℤ)) =
      (∑ i ∈ range (Hm * W), (ccharNegDigit β (v : ℝ) i : ℤ)) +
        ∑ i ∈ Ico (Hm * W) (Jm * W), (ccharNegDigit β (v : ℝ) i : ℤ) :=
    (Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right W hHm)).symm
  unfold cnegSScoreR
  have key : (posDigitSum β (v : ℝ) : ℤ) +
      (∑ i ∈ range (ccharEntryIndex β (v : ℝ)), (ccharNegDigit β (v : ℝ) i : ℤ)) +
      lam (ccharEntryState β (v : ℝ)) =
      (((∑ l ∈ range (H * W), digitAt β (v : ℝ) l : ℕ) : ℤ) +
        ((∑ l ∈ range (Hm * W), ccharNegDigit β (v : ℝ) l : ℕ) : ℤ)) +
      ((∑ l ∈ Ico (H * W) (Jt * W), digitAt β (v : ℝ) l : ℕ) : ℤ) +
      (csmp4Term β (v : ℝ) (Jt * W) : ℤ) +
      ((∑ l ∈ Ico (Hm * W) (Jm * W), ccharNegDigit β (v : ℝ) l : ℕ) : ℤ) +
      cnegSDeep β lam (ccharRemNeg β (v : ℝ) (Jm * W)) := by
    rw [add_assoc _ (∑ i ∈ range (ccharEntryIndex β (v : ℝ)), _), h1, h3, h2]
    push_cast
    ring
  rw [key]
  push_cast
  ring

/-- Paper: c:arithmetic-sampling, case (B): the positive upper grid functions of one copy
read the words `[HW, J_t W)` on good cells. -/
theorem cnegS_pos_upper (hcode : CTorCodeStatement β) (sh : CSampLocalShape β) (ε N : ℝ)
    {R : ℕ} (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ)
    (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (Jt : ℕ) (hHJ : csampH β ε N ≤ Jt) (hJ : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (i : Fin sh.ng) (ϑ : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hgood : ∀ k : Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      csmp4GridIdx R hR (physPoint β (-(x / β ^ (clocUpperB (β := β) ε N k)))) ∉ bad) :
    ∏ k : Fin (clocUpperCount sh ε N), csmp4Fup hR read (csampH β ε N) Jt ϑ k
        (fun m => x * clocUpperV (1 : Fld β) ε N (i, k) m) =
      e (ϑ * ((∑ l ∈ Ico (csampH β ε N * csampW β ε N) (Jt * csampW β ε N),
        digitAt β x l : ℕ) : ℝ)) := by
  set W := csampW β ε N with hWd
  set H := csampH β ε N with hHd
  unfold csmp4Fup
  rw [← e_sum]
  congr 1
  have hk : ∀ k : Fin (clocUpperCount sh ε N),
      (if H + 1 + (k : ℕ) ≤ Jt then ϑ * ((read (csmp4GridIdx R hR
        (fun m => x * clocUpperV (1 : Fld β) ε N (i, k) m))).sum : ℝ) else 0) =
      (if H + 1 + (k : ℕ) ≤ Jt then
        (fun r => ϑ * ((clocWord β x (r * W) W).sum : ℝ)) (H + 1 + k) else 0) := by
    intro k
    split_ifs with hkJ
    · have hpt : (fun m => x * clocUpperV (1 : Fld β) ε N (i, k) m) =
          physPoint β (-(x / β ^ (clocUpperB (β := β) ε N k))) := by
        unfold clocUpperV
        rw [csmp4_upperV_mul ((1 : Fld β) : ℝ) _ _]
        congr 3
        simp
      rw [hpt, csmp4_read_eq hcode hR read bad hread hx
        (by unfold clocUpperB; nlinarith) (hgood k hkJ)]
      congr 4
      unfold clocUpperB
      rw [← hHd, ← hWd]
      rw [show (H + 1 + (k : ℕ) + 1) * W - W = (H + 1 + k) * W by
        rw [add_mul _ 1 W, one_mul, Nat.add_sub_cancel]]
    · rfl
  rw [Finset.sum_congr rfl fun k _ => hk k,
    csmp4_upper_sum (fun r => ϑ * ((clocWord β x (r * W) W).sum : ℝ)) H Jt _ hJ,
    ← Finset.mul_sum, csmp4_upper_blocks x W hHJ]

/-- Paper: c:arithmetic-sampling, case (B): the negative upper grid functions of one copy
(with its own frozen index) read the words `[−J_- W, −H_- W)` and the deep part on good
cells. -/
theorem cnegS_neg_upper (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (lam : ℝ → ℤ) {R W : ℕ} (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ)
    (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * W),
      κ.word.drop W = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ W)
    {v : ℤ} (hv : 0 ≤ v) (Hm Jm n : ℕ) (hHm : 1 ≤ Hm) (hHJ : Hm ≤ Jm) (hJn : Jm < Hm + n)
    (ϑ : ℝ)
    (hg : ∀ k : Fin n, Hm + (k : ℕ) ≤ Jm →
      csmp4GridIdx R hR (cnegPt β ((Hm + k - 1) * W) (v : ℝ)) ∉ bad) :
    ∏ k : Fin n, cnegSFneg β lam hR read Hm Jm W (cnegSIdx Jm W (v : ℝ)) ϑ k
        (fun m => (v : ℝ) * cnegUpV β ((Hm + k - 1) * W) m) =
      e (ϑ * (((∑ l ∈ Ico (Hm * W) (Jm * W), ccharNegDigit β (v : ℝ) l : ℕ) : ℝ) +
        (cnegSDeep β lam (ccharRemNeg β (v : ℝ) (Jm * W)) : ℝ))) := by
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  rw [Finset.prod_congr rfl fun (k : Fin n) _ => cnegS_Fneg_eq hP hd hcode lam hR read bad hread
    hW hv Hm Jm hHm ϑ k (hg k), ← e_sum]
  congr 1
  rw [cnegS_neg_sum (fun r => ϑ * ((cnegNegWord β (v : ℝ) r W).sum : ℝ))
    (ϑ * (cnegSDeep β lam (ccharRemNeg β (v : ℝ) (Jm * W)) : ℝ)) Hm Jm n hHJ hJn,
    ← Finset.mul_sum, ← mul_add]
  congr 2
  rw [← cnegS_negWords_sum hP.2.1 hx W hHJ]
  push_cast
  rfl

/-- Paper: c:arithmetic-sampling, case (B): on good cells, one copy of the grid version (lower
value, positive and negative grid functions, terminal character) is `e(ϑ z_λ(v))`. -/
theorem cnegS_copy_eq (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N)
    (Jt Jm : ℕ) (hHJ : csampH β ε N ≤ Jt) (hJ : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hHm : cnegHm β ε N ≤ Jm) (hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N)
    (hA : csampA1 β ≤ csampH β ε N) (hAm : csampA1 β ≤ cnegHm β ε N)
    (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (i : Fin sh.ng) (ϑ : ℝ) {v : ℤ} (hv : 0 ≤ v)
    (hent : Jm * csampW β ε N ≤ ccharEntryIndex β (v : ℝ))
    (hgood : ∀ k : Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      csmp4GridIdx R hR (physPoint β (-((v : ℝ) / β ^ (clocUpperB (β := β) ε N k)))) ∉ bad)
    (hgoodN : ∀ k : Fin (cnegUpperCount sh ε N), cnegHm β ε N + (k : ℕ) ≤ Jm →
      csmp4GridIdx R hR (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N) (v : ℝ)) ∉ bad) :
    cnegLowerValue β sh.g₀ ε N i (cnegLower ϑ) (v : ℝ) *
        ((∏ k : Fin (clocUpperCount sh ε N), csmp4Fup hR read (csampH β ε N) Jt ϑ k
            (fun m => (v : ℝ) * clocUpperV (1 : Fld β) ε N (i, k) m)) *
          (∏ k : Fin (cnegUpperCount sh ε N), cnegSFneg β lam hR read (cnegHm β ε N) Jm
            (csampW β ε N) (cnegSIdx Jm (csampW β ε N) (v : ℝ)) ϑ k
            (fun m => (v : ℝ) * cnegUpV β ((cnegHm β ε N + k - 1) * csampW β ε N) m))) *
        e (ϑ * (csmp4Term β (v : ℝ) (Jt * csampW β ε N) : ℝ)) =
      e (ϑ * (cnegSScoreR β lam (v : ℝ) : ℝ)) := by
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  have hHm1 : 1 ≤ cnegHm β ε N := by unfold cnegHm; omega
  rw [cnegS_lower_eq hP.2.1 sh.g₀ i ε N ϑ hx hA hAm hW0 hr₀,
    cnegS_pos_upper hcode sh ε N hR read bad hread Jt hHJ hJ i ϑ hx hgood,
    cnegS_neg_upper hP hd hcode lam hR read bad hread hW hv (cnegHm β ε N) Jm _ hHm1 hHm hJm ϑ
      hgoodN,
    cnegS_score_split hP hd lam hv hHJ hHm hent, ← e_add, ← e_add, ← e_add]
  congr 1
  ring

end GelfondSarnak.PisotNumeration
