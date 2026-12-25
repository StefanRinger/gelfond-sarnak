import GelfondSarnak.PisotNumeration.CNegSDecode
import GelfondSarnak.PisotNumeration.CSmp4Prod

/-!
# Case (B) sampling: the negative grid readings

Paper, proof of Proposition `c:arithmetic-sampling`, case (B). At the negative upper label
`b = −(r−1)W` the upper coordinate of an integer argument `v` is `v q_{−(r−1)W}(1)`, which is the
torus point `p_{−(r−1)W}(v) = physPoint(−v β^{(r−1)W})` plus an integer vector
(`cnegS_upV_eq`); its grid cell reads the word of `v` on `[−(r+1)W, −rW)`
(`cnegS_read_neg`).

* `cnegSFneg`: the grid function of a negative label: the digit character of the reading for
  `r < J_-`, the deep character `e(ϑ Φ(dec(I, reading)))` with the frozen index `I` at `r = J_-`,
  and `1` for `r > J_-`;
* `cnegSIdx`: the frozen index `⌊v q_{−J_- W}(1)⌋`;
* `cnegS_neg_sum`: the negative labels `H_- + k`, `k < n`, are the windows `H_- ≤ r < J_-` and
  the deep label `J_-`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Matrix

/-- The grid index is invariant under integer translations. -/
theorem cnegS_gridIdx_add_int {d R : ℕ} (hR : 0 < R) (y : Fin d → ℝ) (n : Fin d → ℤ) :
    csmp4GridIdx R hR (fun m => y m + (n m : ℝ)) = csmp4GridIdx R hR y := by
  funext m
  apply Fin.ext
  simp only [csmp4GridIdx]
  have : ⌊(R : ℝ) * (y m + (n m : ℝ))⌋ = ⌊(R : ℝ) * y m⌋ + (R : ℤ) * n m := by
    rw [mul_add, show (R : ℝ) * (n m : ℝ) = (((R : ℤ) * n m : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
  rw [this, Int.add_mul_emod_self_left]

/-- The negative labels `H_- + k`, `k < n`, are the windows `H_- ≤ r < J_-` and the deep label
`J_-` (if `H_- ≤ J_- < H_- + n`). -/
theorem cnegS_neg_sum (s : ℕ → ℝ) (D : ℝ) (Hm Jm n : ℕ) (hHJ : Hm ≤ Jm) (hJ : Jm < Hm + n) :
    ∑ k : Fin n, (if Hm + (k : ℕ) < Jm then s (Hm + k) else if Hm + (k : ℕ) = Jm then D else 0) =
      ∑ r ∈ Ico Hm Jm, s r + D := by
  set f : ℕ → ℝ := fun k => if Hm + k < Jm then s (Hm + k) else if Hm + k = Jm then D else 0
    with hf
  rw [Fin.sum_univ_eq_sum_range f n, ← Finset.sum_range_add_sum_Ico f (show Jm - Hm ≤ n by omega)]
  congr 1
  · rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [hf]
    rw [if_pos (by omega)]
  · rw [Finset.sum_eq_single_of_mem (Jm - Hm) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
    · simp only [hf]
      rw [if_neg (by omega), if_pos (by omega)]
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      simp only [hf]
      rw [if_neg (by omega), if_neg (by omega)]

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The negative upper coordinates of integer arguments -/

/-- The integer part `A^j (v, 0, …, 0)` of `v q_{−j}(1)`. -/
def cnegSIntPart (v : ℤ) (j : ℕ) : Fin (dimP β) → ℤ :=
  (calgA β ^ j) *ᵥ (fun m => if m = calgIdx0 β then v else 0)

theorem cnegS_ofCoords_e0 (v : ℤ) :
    ofCoords β (fun m => if m = calgIdx0 β then v else 0) = (v : Fld β) := by
  unfold ofCoords
  rw [Finset.sum_eq_single (calgIdx0 β)]
  · simp [calgIdx0]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `v q_{−j}(1) = p_{−j}(v) + A^j (v, 0, …, 0)` for integers `v`. -/
theorem cnegS_upV_eq (v : ℤ) (j : ℕ) :
    (fun m => (v : ℝ) * cnegUpV β j m) =
      fun m => cnegPt β j (v : ℝ) m + (cnegSIntPart v j m : ℝ) := by
  refine eq_of_conjF fun σ => ?_
  have hint : conjF β σ (fun m => (cnegSIntPart (β := β) v j m : ℝ)) =
      (v : ℂ) * σ (gen β) ^ j := by
    rw [conjF_intVec]
    unfold cnegSIntPart
    rw [calgA_pow_ofCoords_mulVec, cnegS_ofCoords_e0, map_mul, map_pow, map_intCast, mul_comm]
  have hsum : (fun m => cnegPt β j (v : ℝ) m + (cnegSIntPart v j m : ℝ)) =
      cnegPt β j (v : ℝ) + fun m => (cnegSIntPart (β := β) v j m : ℝ) := rfl
  rw [hsum, conjF_add, hint, cnegS_conjF_smul]
  unfold cnegPt
  by_cases hσ : σ = realEmb β
  · subst hσ
    rw [conjF_realEmb, conjF_realEmb, cnegS_phys_upV, phys_physPoint, realEmb_apply, coe_gen]
    push_cast; ring
  · rw [cnegS_conjF_upV σ hσ, conjF_physPoint σ hσ]; push_cast; ring

/-- Paper: c:window-reading at a negative label. If the grid cell of `p_{−(r−1)W}(v)` is good,
the reading at the upper coordinate `v q_{−(r−1)W}(1)` is the word of `v` on
`[−(r+1)W, −rW)`. -/
theorem cnegS_read_neg (hβ : 1 < β) (hcode : CTorCodeStatement β) {R W : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * W),
      κ.word.drop W = read g)
    {v : ℤ} (hv : 0 ≤ v) {r : ℕ} (hr : 1 ≤ r)
    (hg : csmp4GridIdx R hR (cnegPt β ((r - 1) * W) (v : ℝ)) ∉ bad) :
    read (csmp4GridIdx R hR (fun m => (v : ℝ) * cnegUpV β ((r - 1) * W) m)) =
      cnegNegWord β (v : ℝ) r W := by
  have hb : 0 < β := by linarith
  have hx0 : (0 : ℝ) ≤ v := by exact_mod_cast hv
  rw [cnegS_upV_eq, cnegS_gridIdx_add_int hR (cnegPt β ((r - 1) * W) (v : ℝ))]
  set x : ℝ := (v : ℝ) * β ^ ((r + 1) * W) with hx
  have hpt : cnegPt β ((r - 1) * W) (v : ℝ) = physPoint β (-(x / β ^ (2 * W))) := by
    unfold cnegPt
    congr 2
    rw [hx, mul_div_assoc]
    congr 1
    rw [eq_div_iff (pow_pos hb _).ne', ← pow_add]
    congr 1
    rcases r with _ | r
    · omega
    · simp only [Nat.add_sub_cancel]; ring
  rw [hpt] at hg ⊢
  rw [csmp4_read_eq hcode hR read bad hread (mul_nonneg hx0 (pow_nonneg hb.le _)) le_rfl hg]
  unfold cnegNegWord
  rw [show 2 * W - W = W by omega]

/-! ### The negative grid functions -/

/-- The frozen index `⌊x q_{−J W}(1)⌋` of the deep reading at depth `J W`. -/
def cnegSIdx (J W : ℕ) (x : ℝ) : Fin (dimP β) → ℤ := fun m => ⌊x * cnegUpV β (J * W) m⌋

variable (β) in
/-- Paper: c:arithmetic-sampling, case (B): the grid function of the negative upper label `k`
(`r = H_- + k`): the digit character of the reading if `r < J_-`, the deep character
`e(ϑ Φ(phys(dec(I, reading))))` with the frozen index `I` if `r = J_-`, and `1` if `r > J_-`. -/
def cnegSFneg (lam : ℝ → ℤ) {R : ℕ} (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ)
    (Hm Jm W : ℕ) (I : Fin (dimP β) → ℤ) (ϑ : ℝ) (k : ℕ) (p : Fin (dimP β) → ℝ) : ℂ :=
  e (if Hm + k < Jm then ϑ * ((read (csmp4GridIdx R hR p)).sum : ℝ)
    else if Hm + k = Jm then ϑ * (cnegSDeep β lam (phys β (fun m =>
      (cnegSDec β (cnegSB0 β) W I (read (csmp4GridIdx R hR p)) m : ℝ))) : ℝ)
    else 0)

theorem cnegSFneg_grid (lam : ℝ → ℤ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Hm Jm W : ℕ) (I : Fin (dimP β) → ℤ) (ϑ : ℝ)
    (k : ℕ) : CUpGridFunction (dimP β) R (cnegSFneg β lam hR read Hm Jm W I ϑ k) :=
  csmp4_gridFun R hR (fun g => g) (fun g => e (if Hm + k < Jm then ϑ * ((read g).sum : ℝ)
    else if Hm + k = Jm then ϑ * (cnegSDeep β lam (phys β (fun m =>
      (cnegSDec β (cnegSB0 β) W I (read g) m : ℝ))) : ℝ) else 0))

theorem cnegSFneg_norm (lam : ℝ → ℤ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Hm Jm W : ℕ) (I : Fin (dimP β) → ℤ) (ϑ : ℝ)
    (k : ℕ) (p : Fin (dimP β) → ℝ) : ‖cnegSFneg β lam hR read Hm Jm W I ϑ k p‖ ≤ 1 := by
  unfold cnegSFneg; rw [norm_e]

/-- Paper: c:arithmetic-sampling, case (B): on good cells, the negative grid function at an
integer argument `v ≥ 0` with its own frozen index is the digit character of the word
`[−(r+1)W, −rW)` for `r < J_-`, and the deep character `e(ϑ Φ(r_{−J_- W}(v)))` at `r = J_-`. -/
theorem cnegS_Fneg_eq (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (lam : ℝ → ℤ) {R W : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * W),
      κ.word.drop W = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ W)
    {v : ℤ} (hv : 0 ≤ v) (Hm Jm : ℕ) (hHm : 1 ≤ Hm) (ϑ : ℝ) (k : ℕ)
    (hg : Hm + k ≤ Jm →
      csmp4GridIdx R hR (cnegPt β ((Hm + k - 1) * W) (v : ℝ)) ∉ bad) :
    cnegSFneg β lam hR read Hm Jm W (cnegSIdx Jm W (v : ℝ)) ϑ k
        (fun m => (v : ℝ) * cnegUpV β ((Hm + k - 1) * W) m) =
      e (if Hm + k < Jm then ϑ * ((cnegNegWord β (v : ℝ) (Hm + k) W).sum : ℝ)
        else if Hm + k = Jm then ϑ * (cnegSDeep β lam (ccharRemNeg β (v : ℝ) (Jm * W)) : ℝ)
        else 0) := by
  unfold cnegSFneg
  congr 1
  split_ifs with h1 h2
  · rw [cnegS_read_neg hP.2.1 hcode hR read bad hread hv (by omega) (hg (by omega))]
  · rw [cnegS_read_neg hP.2.1 hcode hR read bad hread hv (by omega) (hg (by omega)), ← h2]
    unfold cnegSIdx
    rw [h2, cnegS_phys_decode hP hd hv Jm W hW]
  · rfl

end GelfondSarnak.PisotNumeration
