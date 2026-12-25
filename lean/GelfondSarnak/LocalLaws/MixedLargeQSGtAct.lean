import GelfondSarnak.LocalLaws.MixedLargeQSGt

/-!
# Mixed character bounds, case Q: the grid version is the actual summand

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, "Replacements
before translation": with the exact lower Zeckendorf function (`mixedQGz0`), the grid version
`G̃` of the summand equals the actual summand at every integer `n` whose values `R_i(n)` are
natural numbers below `Q^{J}` (`J = ⌈L_* log_Q N⌉`; the ordinary windows cover every digit) and
whose used Zeckendorf upper coordinates `R_i(n) b_{h_r}` (`H_z < r ≤ J_z`) are not `1/⌈Q^5⌉`-near
a cell frontier (`mixedQ_Gt0_eq_act`).

* `mixedQZh_lt`: `h_{r−1} < h_r` for `Q > 2` (copy of `PisotNumeration.COst.costl_h_lt` for the radix
  `Q = q^{⌊ε log_q N⌋}` of case Q);
* `mixedQ_lowerOrd`: the ordinary lower windows `u = 1, …, H` read the blocks `0, …, H − 1`;
* `mixedQ_ordSplit`: `s_q(V) = ∑_{h < H} s_q(block_h) + ∑_{k < J − H} s_q(block_{H+k})`;
* `mixedQ_zeckLow`: the exact lower Zeckendorf function at `φ V` reads the digits below `h`;
* `mixedQ_upper_split`: the product over the labels of the frame, group by group.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## The Zeckendorf window ends -/

theorem mixedQZh_zero (q : ℕ) (ε N : ℝ) : mixedQZh q ε N 0 = 0 := by
  unfold mixedQZh; rw [pow_zero]; exact costl_first_one

/-- `1 ≤ h_r` for `r ≥ 1` (`Q > 1`). -/
theorem mixedQZh_pos {q : ℕ} {ε N : ℝ} (hQ : (1 : ℝ) < mixedQRadix q ε N) {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ mixedQZh q ε N r :=
  (costl_first_bounds mixedZeckA_bounded (one_lt_pow₀ hQ (by omega))).1

/-- `Q^r ≤ q_{h_r} ≤ 2 Q^r` for `r ≥ 1`. -/
theorem mixedQZh_bounds {q : ℕ} {ε N : ℝ} (hQ : (1 : ℝ) < mixedQRadix q ε N) {r : ℕ}
    (hr : 1 ≤ r) :
    (mixedQRadix q ε N : ℝ) ^ r ≤ COst.q mixedZeckA (mixedQZh q ε N r) ∧
      (COst.q mixedZeckA (mixedQZh q ε N r) : ℝ) ≤ 2 * (mixedQRadix q ε N : ℝ) ^ r := by
  obtain ⟨-, h1, h2⟩ := costl_first_bounds mixedZeckA_bounded (one_lt_pow₀ hQ (by omega) :
    (1 : ℝ) < (mixedQRadix q ε N : ℝ) ^ r)
  refine ⟨h1, ?_⟩
  have : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [this] at h2
  exact h2

/-- `h_{r−1} < h_r` for `Q > 2`, `r ≥ 1`. (Copy of `PisotNumeration.COst.costl_h_lt` with the radix of
case Q in place of `N^ε`, `a ≡ 1`.) -/
theorem mixedQZh_lt {q : ℕ} {ε N : ℝ} (hQ : (2 : ℝ) < mixedQRadix q ε N) {r : ℕ} (hr : 1 ≤ r) :
    mixedQZh q ε N (r - 1) < mixedQZh q ε N r := by
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQdef
  have hb := mixedZeckA_bounded
  have hQ1 : 1 < Q := by linarith
  have hQr : 1 < Q ^ r := one_lt_pow₀ hQ1 (by omega)
  obtain ⟨-, hr1, -⟩ := costl_first_bounds hb hQr
  have hQpow : Q ^ r = Q * Q ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  by_contra hc
  push Not at hc
  have hmono : COst.q mixedZeckA (mixedQZh q ε N r) ≤ COst.q mixedZeckA (mixedQZh q ε N (r - 1)) :=
    cost_q_mono hb hc
  have hm1 : (COst.q mixedZeckA (mixedQZh q ε N (r - 1)) : ℝ) ≤ 2 * Q ^ (r - 1) := by
    rcases Nat.eq_zero_or_pos (r - 1) with h0 | h0
    · rw [h0, mixedQZh_zero, pow_zero]; simp [COst.q]
    · exact (mixedQZh_bounds hQ1 h0).2
  have hmR : (COst.q mixedZeckA (mixedQZh q ε N r) : ℝ) ≤
      COst.q mixedZeckA (mixedQZh q ε N (r - 1)) := by exact_mod_cast hmono
  have hpos : 0 < Q ^ (r - 1) := pow_pos (by linarith) _
  have : Q ^ r ≤ 2 * Q ^ (r - 1) := hr1.trans (hmR.trans hm1)
  rw [hQpow] at this
  nlinarith

theorem mixedQZh_strictMono {q : ℕ} {ε N : ℝ} (hQ : (2 : ℝ) < mixedQRadix q ε N) :
    StrictMono (mixedQZh q ε N) :=
  strictMono_nat_of_lt_succ fun n => by
    have := mixedQZh_lt hQ (r := n + 1) (by omega)
    simpa using this

/-! ## The ordinary digits -/

/-- Paper: `cllt:mixed-translation`, "The exact readout at endpoint `Q_a^u` is
`e(α s_{q_a}(⌊Q_a{v/Q_a^u}⌋))`": the lower windows `u = 1, …, H` of a natural `V`. -/
theorem mixedQ_lowerOrd {q Q : ℕ} (hQ : 0 < Q) (c : ℝ) (V : ℕ) (H : ℕ) :
    ∏ u ∈ Icc 1 H, digitWindow q Q (fun d => c * (d : ℝ)) ((V : ℝ) / (Q : ℝ) ^ u) =
      GelfondSarnak.e (c * ∑ h ∈ range H, (digitSum q (integerBlock Q h V) : ℝ)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [prod_Icc_succ_top (by omega), ih, sum_range_succ, mul_add, GelfondSarnak.e_add]
    congr 1
    unfold digitWindow digitCharacter
    rw [windowReadout_div_pow hQ, Int.floor_natCast]
    have := weightedDigitSum_mul q (integerBlock Q H (V : ℤ)) c (fun d => (d : ℝ))
    rw [this, weightedDigitSum_cast]

/-- `s_q(V) = ∑_{h < H} s_q(block_h(V)) + ∑_{k < M − H} s_q(block_{H+k}(V))` for
`V < (q^b)^M`. -/
theorem mixedQ_ordSplit {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) {H M : ℕ} (hHM : H ≤ M) (V : ℕ)
    (hV : (V : ℤ) < ((q ^ b : ℕ) : ℤ) ^ M) :
    (digitSum q V : ℝ) = ∑ h ∈ range H, (digitSum q (integerBlock (q ^ b) h V) : ℝ) +
      ∑ k ∈ range (M - H), (digitSum q (integerBlock (q ^ b) (H + k) V) : ℝ) := by
  have h1 := mixeds_ordZ_split hq hb hHM (V : ℤ) (Nat.cast_nonneg V) hV
  unfold ordZ at h1
  rw [Int.toNat_natCast] at h1
  rw [h1]
  congr 1
  have h2 := weightedDigitSum_integerRemainder_blocks hq hb (fun d => (d : ℝ)) (by simp) H (V : ℤ)
  simp only [weightedDigitSum_cast] at h2
  rw [h2]

/-! ## The Zeckendorf digits -/

/-- The exact lower Zeckendorf function at `φ V` reads the digits of `V` below `h`. -/
theorem mixedQ_zeckLow (c : ℝ) (h V : ℕ) :
    mixedQZLow c h (mixedPhi * (V : ℝ)) =
      GelfondSarnak.e (c * ((∑ l ∈ range h, digit mixedZeckA l V : ℕ) : ℝ)) := by
  unfold mixedQZLow
  rw [mixedQ_phi_mul]
  have h1 := costk_Z_add_int mixedZeckA_bounded h (alpha mixedZeckA * (V : ℝ)) (V : ℤ)
  rw [Int.cast_natCast] at h1
  rw [h1, costs_costcZ_int mixedZeckA_bounded, eR_eq_e]

/-! ## The upper labels, group by group -/

section split

variable {sh : MixedQShape} (pp : MixedQSPoly sh) (θ α : ℝ) (Lstar ε N : ℝ) (Jz : ℕ)

/-- The product of the upper factors over the frame of case Q, group by group. -/
theorem mixedQ_upper_split
    (hne : Nonempty (MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N)))
    (z : ℤ) :
    ∏ b : (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).L, ∏ j : Fin 1,
      mixedQFup θ α Lstar ε N Jz b j (fun m => mixedQVR pp
        ((mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).grp b) z *
          (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).v b m) =
    ∏ i, ((∏ k : Fin (mixedQnO sh.q sh.s Lstar ε N),
        GelfondSarnak.e (ccharSign i * α * (mixedsORead sh.q (mixedQRadix sh.q ε N)
          (fun m => mixedQVR pp i z * mixedsOV (mixedQRadix sh.q ε N)
            (mixedQH1 sh.q sh.s ε N + 1 + k) m) : ℝ))) *
      ∏ k : Fin (mixedQnZ sh.q sh.s Lstar ε N),
        GelfondSarnak.e (if mixedQHz sh.q sh.s ε N + 1 + (k : ℕ) ≤ Jz then
          ccharSign i * θ * (costsReadSum mixedZeckA
            (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + k))
            (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k))
            ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊
            (mixedQ_R5_pos sh.q (by have := sh.q_ge; omega) ε N)
            (fun m => mixedQVR pp i z *
              bvec mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k)) m) : ℝ)
          else 0)) := by
  change ∏ b : MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N),
    ∏ j : Fin 1, _ = _
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  congr 1
  · rw [Fintype.prod_sigma, Fin.prod_univ_one]
    refine prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_one]
    rfl
  · refine prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_one]
    rfl

end split

/-! ## The grid version with the exact lower functions -/

section act

variable {sh : MixedQShape} (pp : MixedQSPoly sh) (θ α : ℝ) (D : Polynomial ℝ) (Lstar ε N : ℝ)
  (Jz : ℕ)

/-- The structural hypotheses on the indices: `W = ⌊ε log_q N⌋ ≥ 1`, `Q > 2`, `H_1 ≤ J`,
`1 ≤ H_z ≤ J_z ≤ J`. -/
structure MixedQIdxOK (q s : ℕ) (Lstar ε N : ℝ) (Jz : ℕ) : Prop where
  hW : 1 ≤ ⌊ε * Real.logb q N⌋₊
  hQ2 : (2 : ℝ) < mixedQRadix q ε N
  hH1 : mixedQH1 q s ε N ≤ mixedQJtop q Lstar ε N
  hHz1 : 1 ≤ mixedQHz q s ε N
  hHJ : mixedQHz q s ε N ≤ Jz
  hJ : Jz ≤ mixedQJtop q Lstar ε N

/-- Paper: `cllt:mixed-translation`, case Q. For one group and a natural value `V` below
`Q^J` whose used Zeckendorf upper coordinates are not near a frontier, the lower factors, the
upper factors and the high part multiply to `e(±(θ z(V) + α s_q(V)))`. -/
theorem mixedQ_group_eq (hidx : MixedQIdxOK sh.q sh.s Lstar ε N Jz) (i : Fin sh.ng) (V : ℕ)
    (hcov : (V : ℤ) < (mixedQRadix sh.q ε N : ℤ) ^ mixedQJtop sh.q Lstar ε N)
    (hgood : ∀ k : Fin (mixedQnZ sh.q sh.s Lstar ε N), mixedQHz sh.q sh.s ε N + 1 + (k : ℕ) ≤ Jz →
      (V : ℝ) • bvec mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k)) ∉
        costlNearB mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + k))
          (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k))
          (1 / (⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ : ℝ))) :
    (mixedQGz0 θ ε N i (V : ℝ) * ∏ u ∈ Icc 1 (mixedQH1 sh.q sh.s ε N),
        digitWindow sh.q (mixedQRadix sh.q ε N) (fun d => ccharSign i * α * (d : ℝ))
          ((V : ℝ) / (mixedQRadix sh.q ε N : ℝ) ^ u)) *
      ((∏ k : Fin (mixedQnO sh.q sh.s Lstar ε N),
        GelfondSarnak.e (ccharSign i * α * (mixedsORead sh.q (mixedQRadix sh.q ε N)
          (fun m => (V : ℝ) * mixedsOV (mixedQRadix sh.q ε N)
            (mixedQH1 sh.q sh.s ε N + 1 + k) m) : ℝ))) *
      ∏ k : Fin (mixedQnZ sh.q sh.s Lstar ε N),
        GelfondSarnak.e (if mixedQHz sh.q sh.s ε N + 1 + (k : ℕ) ≤ Jz then
          ccharSign i * θ * (costsReadSum mixedZeckA
            (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + k))
            (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k))
            ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊
            (mixedQ_R5_pos sh.q (by have := sh.q_ge; omega) ε N)
            (fun m => (V : ℝ) *
              bvec mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k)) m) : ℝ)
          else 0)) *
      GelfondSarnak.e (ccharSign i * θ * costsHigh mixedZeckA (mixedQZh sh.q ε N Jz) V) =
    GelfondSarnak.e (ccharSign i * (θ * (zeckSum V : ℝ) + α * (digitSum sh.q V : ℝ))) := by
  obtain ⟨hW, hQ2, hH1, hHz1, hHJ, hJ⟩ := hidx
  set Q := mixedQRadix sh.q ε N with hQdef
  set H₁ := mixedQH1 sh.q sh.s ε N with hH₁
  set Hz := mixedQHz sh.q sh.s ε N with hHzd
  set h := mixedQZh sh.q ε N with hhd
  set R := ⌈(Q : ℝ) ^ 5⌉₊ with hRd
  have hQ0 : 0 < Q := by
    have : (0 : ℝ) < Q := by linarith
    exact_mod_cast this
  have hQ1 : (1 : ℝ) < Q := by linarith
  have hsm : StrictMono h := mixedQZh_strictMono hQ2
  have hmono : Monotone h := hsm.monotone
  have hb := mixedZeckA_bounded
  set cθ := ccharSign i * θ with hcθ
  set cα := ccharSign i * α with hcα
  -- lower Zeckendorf
  have hLz : mixedQGz0 θ ε N i (V : ℝ) =
      GelfondSarnak.e (cθ * ((∑ l ∈ range (h Hz), digit mixedZeckA l V : ℕ) : ℝ)) := by
    unfold mixedQGz0; exact mixedQ_zeckLow cθ (h Hz) V
  -- lower ordinary
  have hLo := mixedQ_lowerOrd (q := sh.q) hQ0 cα V H₁
  -- upper ordinary
  have hUo : ∏ k : Fin (mixedQnO sh.q sh.s Lstar ε N),
      GelfondSarnak.e (cα * (mixedsORead sh.q Q
        (fun m => (V : ℝ) * mixedsOV Q (H₁ + 1 + k) m) : ℝ)) =
      GelfondSarnak.e (cα * ∑ k ∈ range (mixedQnO sh.q sh.s Lstar ε N),
        (digitSum sh.q (integerBlock Q (H₁ + k) V) : ℝ)) := by
    rw [costs_e_sum, mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun k => cα * (digitSum sh.q (integerBlock Q (H₁ + k) V) : ℝ))]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    congr 2
    have := mixedsORead_eq sh.q Q hQ0 (V : ℤ) (H₁ + k)
    rw [Int.cast_natCast] at this
    rw [show H₁ + 1 + (k : ℕ) = H₁ + k + 1 by omega, this]
  -- upper Zeckendorf
  have hUz : ∏ k : Fin (mixedQnZ sh.q sh.s Lstar ε N),
      GelfondSarnak.e (if Hz + 1 + (k : ℕ) ≤ Jz then
        cθ * (costsReadSum mixedZeckA (h (Hz + k)) (h (Hz + 1 + k)) R
          (mixedQ_R5_pos sh.q (by have := sh.q_ge; omega) ε N)
          (fun m => (V : ℝ) * bvec mixedZeckA (h (Hz + 1 + k)) m) : ℝ) else 0) =
      GelfondSarnak.e (cθ * ((∑ l ∈ Ico (h Hz) (h Jz), digit mixedZeckA l V : ℕ) : ℝ)) := by
    rw [costs_e_sum]
    congr 1
    have hk : ∀ k : Fin (mixedQnZ sh.q sh.s Lstar ε N),
        (if Hz + 1 + (k : ℕ) ≤ Jz then
          cθ * (costsReadSum mixedZeckA (h (Hz + k)) (h (Hz + 1 + k)) R
            (mixedQ_R5_pos sh.q (by have := sh.q_ge; omega) ε N)
            (fun m => (V : ℝ) * bvec mixedZeckA (h (Hz + 1 + k)) m) : ℝ) else 0) =
        (if Hz + 1 + (k : ℕ) ≤ Jz then cθ *
          ((∑ l ∈ Ico (h (Hz + 1 + k - 1)) (h (Hz + 1 + k)), digit mixedZeckA l V : ℕ) : ℝ)
          else 0) := by
      intro k
      split_ifs with hkJ
      · congr 2
        rw [show Hz + 1 + (k : ℕ) - 1 = Hz + k by omega]
        exact costs_upper_read hb (mixedQ_R5_pos sh.q (by have := sh.q_ge; omega) ε N)
          (mixedQZh_pos hQ1 (by omega)) (hsm (by omega)) V (hgood k hkJ)
      · rfl
    rw [sum_congr rfl fun k _ => hk k]
    have hJ' : Jz ≤ Hz + mixedQnZ sh.q sh.s Lstar ε N := by
      unfold mixedQnZ; omega
    rw [costs_reindex (mixedQnZ sh.q sh.s Lstar ε N) Hz Jz hJ' (fun r => cθ *
      ((∑ l ∈ Ico (h (r - 1)) (h r), digit mixedZeckA l V : ℕ) : ℝ))]
    rw [← mul_sum]
    congr 1
    rw [← Nat.cast_sum, costs_windows_sum h hmono (fun l => digit mixedZeckA l V) Hz Jz hHJ]
  -- the ordinary split
  have hsplit := mixedQ_ordSplit (q := sh.q) (b := ⌊ε * Real.logb sh.q N⌋₊) sh.q_ge hW hH1 V
    (by rw [show ((sh.q ^ ⌊ε * Real.logb sh.q N⌋₊ : ℕ) : ℤ) = (Q : ℤ) from rfl]; exact hcov)
  change (digitSum sh.q V : ℝ) = ∑ x ∈ range H₁, (digitSum sh.q (integerBlock Q x V) : ℝ) +
      ∑ k ∈ range (mixedQJtop sh.q Lstar ε N - H₁),
        (digitSum sh.q (integerBlock Q (H₁ + k) V) : ℝ) at hsplit
  -- the Zeckendorf split
  have hz : (zeckSum V : ℝ) = ((∑ l ∈ range (h Hz), digit mixedZeckA l V : ℕ) : ℝ) +
      ((∑ l ∈ Ico (h Hz) (h Jz), digit mixedZeckA l V : ℕ) : ℝ) +
      costsHigh mixedZeckA (h Jz) V := by
    rw [← mixedZeckA_z]
    unfold costsHigh
    have hle : h Hz ≤ h Jz := hmono hHJ
    push_cast
    rw [← sum_range_add_sum_Ico _ hle]
    ring
  rw [hLz, hLo, hUo, hUz, ← GelfondSarnak.e_add, ← GelfondSarnak.e_add, ← GelfondSarnak.e_add,
    ← GelfondSarnak.e_add]
  congr 1
  rw [hz, hsplit]
  unfold mixedQnO
  rw [hcθ, hcα]
  ring

/-- Paper: `cllt:mixed-translation`, case Q, "Replacements before translation": with the exact
lower Zeckendorf functions, the grid version of the summand is the actual summand at every
integer `n` with natural values `R_i(n) < Q^J` whose used Zeckendorf upper coordinates are not
`1/⌈Q^5⌉`-near a cell frontier. -/
theorem mixedQ_Gt0_eq_act (hidx : MixedQIdxOK sh.q sh.s Lstar ε N Jz)
    (hne : Nonempty (MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N)))
    (n : ℤ) (hVN : ∀ i, ((mixedQVN pp i n : ℕ) : ℝ) = mixedQVR pp i n)
    (hcov : ∀ i, ((mixedQVN pp i n : ℕ) : ℤ) <
      (mixedQRadix sh.q ε N : ℤ) ^ mixedQJtop sh.q Lstar ε N)
    (hgood : ∀ i (k : Fin (mixedQnZ sh.q sh.s Lstar ε N)),
      mixedQHz sh.q sh.s ε N + 1 + (k : ℕ) ≤ Jz →
      ((mixedQVN pp i n : ℕ) : ℝ) •
          bvec mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k)) ∉
        costlNearB mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + k))
          (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k))
          (1 / (⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ : ℝ))) :
    mixedQGt pp θ α D Lstar ε N Jz (mixedQGz0 θ ε N) hne n = mixedQAct pp θ α D n := by
  unfold mixedQGt
  rw [mixedQ_upper_split]
  have hG := fun i => mixedQ_group_eq (sh := sh) θ α Lstar ε N Jz hidx i (mixedQVN pp i n)
    (hcov i) (hgood i)
  simp only [← hVN] at hG ⊢
  unfold mixedQTerm mixedQAct
  simp only [Fin.prod_univ_one, mixedQLower]
  rw [GelfondSarnak.e_sum]
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show ∀ x a b c : ℂ, x * a * b * c = x * (a * b * c) from fun _ _ _ _ => by ring, hG i,
    ← GelfondSarnak.e_add]
  congr 1
  ring

end act

end GelfondSarnak.LocalLaws
