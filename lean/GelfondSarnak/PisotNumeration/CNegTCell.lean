import GelfondSarnak.PisotNumeration.CNegTBox
import GelfondSarnak.PisotNumeration.CNegSCell
import GelfondSarnak.PisotNumeration.CSmp4Cell

/-!
# Case (B) sampling: bad cells at the negative upper coordinates

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), "Before translating, the
coordinate `p_{b'}(R_{1j}(y)/c)` has box discrepancy `O(X^{−2χ})` … the leading coefficient is
`a = A_0 m'^s ∑_{σ≠1} ξ(k)^σ β_σ^{−b'}` for `b' < 0` … `c:negative-frequency` gives
`(Y')^s |a| ≫ X^{δ/2}`."

* `cnegT_neg_cell_count`: the analogue of `csmp4_cell_count` for `p_{−j}`: for an
  integer-valued polynomial `V` whose phases `V φ_j(k)`, `0 < |k| ≤ R`, have intermediate
  leading coefficients, at most `64^d V_b (L + R^d L^{1−κ})` sample points fall into a set of
  bad cells of volume `V_b`;
* `cnegT_V_int`: the copies are integers at integers;
* `cnegT_gridI_neg`: the negative grid-bad points of a box, from a lower bound `f_lo` for the
  negative frequencies (supplied by `c:negative-frequency`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cnegT_freq_abs_re (k : Fin (dimP β) → ℤ) (j : ℕ) :
    |(cnegFreq β k j).re| = ‖cnegFreq β k j‖ := by
  conv_rhs => rw [cnegS_freq_eq_re]
  rw [Complex.norm_real, Real.norm_eq_abs]

open Classical in
/-- Paper: c:arithmetic-sampling, case (B): the proportion of sample points whose negative
upper coordinate lies in a bad grid cell. -/
theorem cnegT_neg_cell_count {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s →
      (∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m) → ∀ j : ℕ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (η - s) ≤ ‖cnegFreq β k j‖ * |V.coeff s| ∧
        ‖cnegFreq β k j‖ * |V.coeff s| ≤ (L : ℝ) ^ (-η)) →
      (((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤
        64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
  obtain ⟨κ, L₀, hκ, hcount⟩ := cnegS_grid_count (β := β) hs hη hη1
  refine ⟨κ, L₀, hκ, fun R hR0 hR cellBad Vb hVb hvol L hL A₀ V hV hint j hcoef => ?_⟩
  set K : ℕ := R / 8 - 1 with hK
  have hK1 : K + 1 = R / 8 := by omega
  have hKR : 8 * (K + 1) ≤ R := by rw [hK1]; exact Nat.mul_div_le R 8
  set Bset : Finset (Fin (dimP β) → Fin R) := cellBad.toFinset with hBset
  have hKRr : ((K : ℝ) + 1) ≤ R := by
    have : ((K + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast (show K + 1 ≤ R by omega)
    exact_mod_cast this
  have hcond : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ m, |k m| ≤ K) →
      (L : ℝ) ^ (η - s) ≤ |(cnegFreq β k j).re * V.coeff s| ∧
      |(cnegFreq β k j).re * V.coeff s| ≤ (L : ℝ) ^ (-η) := by
    intro k hk hkK
    have hnorm : (‖k‖ : ℝ) ≤ R := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
      rw [Int.norm_eq_abs]
      have : ((|k m| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK m
      push_cast at this
      linarith
    rw [abs_mul, cnegT_freq_abs_re]
    exact hcoef k hk hnorm
  have hc := hcount R K hR0 hKR Bset L hL A₀ V hV hint j hcond
  have hsub : ((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
        (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)) ⊆
      ((range L).filter (fun n : ℕ => ∃ g ∈ Bset,
        ctorProj (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ ctorCell R g)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, _, Set.mem_toFinset.mpr hn.2, csmp4_mem_cell R hR0 _⟩
  have hcard1 : (((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
        (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤
      (((range L).filter (fun n : ℕ => ∃ g ∈ Bset,
        ctorProj (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ ctorCell R g)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hvol' : volume (⋃ g ∈ Bset, ctorCell R g) ≤ ENNReal.ofReal Vb := by
    have : (⋃ g ∈ Bset, ctorCell R g) = ⋃ g ∈ cellBad, ctorCell R g := by
      ext q; simp [hBset]
    rw [this]; exact hvol
  have hB := csmp4_card_bad_le hR0 Bset hVb hvol'
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h16 : (R : ℝ) / 16 ≤ (K : ℝ) + 1 := by
    have := csmp4_div8_ge hR
    rw [← hK1] at this; push_cast at this; exact this
  have hratio : 4 / ((K : ℝ) + 1) * R ≤ 64 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hpart : (0 : ℝ) ≤ L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ) := by positivity
  have hpart2 : L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ) ≤
      L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ) := by
    have : ((K : ℝ) + 1) ^ dimP β ≤ (R : ℝ) ^ dimP β := pow_le_pow_left₀ hK0.le hKRr _
    have hLk : 0 ≤ (L : ℝ) ^ (1 - κ) := Real.rpow_nonneg hL0 _
    nlinarith
  calc _ ≤ _ := hcard1
    _ ≤ (4 / ((K : ℝ) + 1)) ^ dimP β * Bset.card *
          (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ)) := hc
    _ ≤ (4 / ((K : ℝ) + 1)) ^ dimP β * (Vb * (R : ℝ) ^ dimP β) *
          (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
        have h4 : 0 ≤ (4 / ((K : ℝ) + 1)) ^ dimP β := by positivity
        calc (4 / ((K : ℝ) + 1)) ^ dimP β * Bset.card *
              (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ))
            ≤ (4 / ((K : ℝ) + 1)) ^ dimP β * (Vb * (R : ℝ) ^ dimP β) *
              (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB h4) hpart
          _ ≤ _ := mul_le_mul_of_nonneg_left hpart2 (by positivity)
    _ = (4 / ((K : ℝ) + 1) * R) ^ dimP β * Vb *
          (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by rw [mul_pow]; ring
    _ ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
        have hpos : 0 ≤ 4 / ((K : ℝ) + 1) * R := by positivity
        have : (4 / ((K : ℝ) + 1) * R) ^ dimP β ≤ 64 ^ dimP β := pow_le_pow_left₀ hpos hratio _
        have hrest : 0 ≤ Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by positivity
        nlinarith

/-- The copies `R_ij(z) = P(m_i z + j) + b_j` are integers at integers. -/
theorem cnegT_V_int {sh : CSampLocalShape β} (pp : CSmp2Poly sh)
    (hdiv : ∀ x : ℤ, (pp.Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l)
    (i : Fin sh.ng) (j : Fin sh.nS) (z : ℤ) : ∃ v : ℤ, csmp4V pp i j (z : ℝ) = v := by
  obtain ⟨q, hq⟩ := hdiv (pp.mm i * z + pp.jj j)
  refine ⟨q + pp.bsh (pp.jj j), ?_⟩
  unfold csmp4V csmp2PolyR
  have hB0 : (pp.Bp : ℝ) ≠ 0 := by exact_mod_cast pp.Bp_pos
  have h := congrArg (fun z : ℤ => (z : ℝ)) hq
  push_cast at h ⊢
  rw [h, mul_div_cancel_left₀ _ hB0]

open Classical in
/-- Paper: c:arithmetic-sampling, case (B): the negative grid-bad points of a box, from a
lower bound `f_lo` for the negative frequencies at the used labels. -/
theorem cnegT_grid_neg (hP : IsPisot β) (hd : 2 ≤ dimP β) {sh : CSampLocalShape β}
    (pp : CSmp2Poly sh) {ε N η κ L₀ flo Cw' cw : ℝ} {R : ℕ} (hR0 : 0 < R) (hR16 : 16 ≤ R)
    (cellBad : Set (Fin (dimP β) → Fin R)) (hCw' : 0 ≤ Cw')
    (hvol : volume (⋃ g ∈ cellBad, ctorCell R g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε N ^ (-cw)))
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ sh.s →
      (∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m) → ∀ j : ℕ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (η - sh.s) ≤ ‖cnegFreq β k j‖ * |V.coeff sh.s| ∧
        ‖cnegFreq β k j‖ * |V.coeff sh.s| ≤ (L : ℝ) ^ (-η)) →
      (((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤
        64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)))
    (hdiv : ∀ x : ℤ, (pp.Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l)
    (Jm : ℕ) (A₀ : ℤ) (L Lc : ℕ) (hLL : L ≤ Lc) (hL₀ : L₀ ≤ Lc)
    (hfreq : ∀ jj : ℕ, (cnegHm β ε N - 1) * csampW β ε N ≤ jj →
      jj ≤ (Jm - 1) * csampW β ε N → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        flo ≤ ‖cnegFreq β k jj‖)
    (hup : ∀ i, (R : ℝ) * cnegSDualM β *
      csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) *
        |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤ (Lc : ℝ) ^ (-η))
    (hlow : ∀ i, (Lc : ℝ) ^ (η - sh.s) ≤ flo * |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s|) :
    (((Finset.range L).filter (fun n : ℕ => cnegTNegBad pp ε N hR0 cellBad Jm (A₀ + n))).card
      : ℝ) ≤ sh.ng * sh.nS * cnegUpperCount sh ε N *
        (64 ^ dimP β * (Cw' * csampQ β ε N ^ (-cw)) *
          ((Lc : ℝ) + (R : ℝ) ^ dimP β * (Lc : ℝ) ^ (1 - κ))) := by
  have hβ : 1 < β := hP.2.1
  have hQ0 : 0 < csampQ β ε N := pow_pos (by linarith) _
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  have hVb0 : 0 ≤ Cw' * csampQ β ε N ^ (-cw) := mul_nonneg hCw' (Real.rpow_nonneg hQ0.le _)
  have hBnd0 : 0 ≤ 64 ^ dimP β * (Cw' * csampQ β ε N ^ (-cw)) *
      ((Lc : ℝ) + (R : ℝ) ^ dimP β * (Lc : ℝ) ^ (1 - κ)) := by
    have : 0 ≤ (Lc : ℝ) ^ (1 - κ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  refine cnegT_neg_gridbad_card pp ε N hR0 cellBad Jm A₀ L hBnd0 fun i j k hk => ?_
  obtain ⟨hVe, hVd, hVc⟩ := csmp4V_poly pp i j
  set V := csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) 0 with hV
  set jj := (cnegHm β ε N + k - 1) * csampW β ε N with hjj
  have hjj1 : (cnegHm β ε N - 1) * csampW β ε N ≤ jj :=
    Nat.mul_le_mul_right _ (by omega)
  have hjj2 : jj ≤ (Jm - 1) * csampW β ε N := Nat.mul_le_mul_right _ (by omega)
  have hVint : ∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m := fun n => by
    rw [hVe]; exact cnegT_V_int pp hdiv i j _
  have hcoef : ∀ kk : Fin (dimP β) → ℤ, kk ≠ 0 → (‖kk‖ : ℝ) ≤ R →
      (Lc : ℝ) ^ (η - sh.s) ≤ ‖cnegFreq β kk jj‖ * |V.coeff sh.s| ∧
      ‖cnegFreq β kk jj‖ * |V.coeff sh.s| ≤ (Lc : ℝ) ^ (-η) := by
    intro kk hkk hkR
    rw [hVc]
    have hA0 : 0 ≤ |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| := abs_nonneg _
    constructor
    · exact (hlow i).trans (mul_le_mul_of_nonneg_right (hfreq jj hjj1 hjj2 kk hkk hkR) hA0)
    · refine le_trans ?_ (hup i)
      have h1 := cnegS_freq_upper hP hd kk jj
      have h2 : csampRho β ^ jj ≤ csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) :=
        pow_le_pow_of_le_one hρ0.le hρ1.le hjj1
      have hM := cnegS_dualM_nonneg (β := β)
      have h3 : ‖cnegFreq β kk jj‖ ≤ (R : ℝ) * cnegSDualM β *
          csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) := by
        refine h1.trans ?_
        have := mul_le_mul (mul_le_mul_of_nonneg_right hkR hM) h2 (pow_nonneg hρ0.le _)
          (by positivity)
        exact this
      exact mul_le_mul_of_nonneg_right h3 hA0
  have hcount := hcell R hR0 hR16 cellBad _ hVb0 hvol Lc hL₀ A₀ V hVd.le hVint jj hcoef
  refine le_trans ?_ hcount
  have hsub : (Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
        (cnegPt β jj (csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad) ⊆
      (Finset.range Lc).filter (fun n : ℕ => csmp4GridIdx R hR0
        (cnegPt β jj (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨by omega, ?_⟩
    rw [hVe]; exact hn.2
  exact_mod_cast Finset.card_le_card hsub

/-!
# Case (B) sampling: auxiliary estimates

Paper, proof of Proposition `c:arithmetic-sampling`, case (B).

* `cnegT_upV_le`: `|q_{−j}(1)_m| ≤ ρ^j · cnegSDualM` (the frozen index direction is small);
* `cnegT_polyR_ge`: `P(x) ≥ x^s/(2B_p)` for `x ≥ 1 + 2sC_a` (lower bound of the copies);
* `cnegT_Jm`: the choice of the deep label `J_-` with `T ≤ ρ^{J_- W} Z ≤ T ρ^{−W}`;
* `cnegT_T4`: the error of the frozen-index changes.
-/

section
open GelfondSarnak.Pisot Finset

/-- `|q_{−j}(1)_m| ≤ ρ^j · cnegSDualM`. -/
theorem cnegT_upV_le (hρ0 : 0 ≤ csampRho β) (j : ℕ) (m : Fin (dimP β)) :
    |cnegUpV β j m| ≤ csampRho β ^ j * cnegSDualM β := by
  refine cnegS_coord_le_of_conj (pow_nonneg hρ0 _) (fun σ => ?_) m
  by_cases hσ : σ = realEmb β
  · subst hσ
    rw [conjF_realEmb, cnegS_phys_upV]
    simp only [Complex.ofReal_zero, norm_zero]
    exact pow_nonneg hρ0 _
  · rw [cnegS_conjF_upV σ hσ, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (csep_le_rho hσ) j

omit [Fact (IsIntegral ℤ β)] in
/-- A lower bound for `csmp2PolyR` with positive integral leading coefficient. -/
theorem cnegT_polyR_ge {s : ℕ} (hs : 1 ≤ s) {a : ℕ → ℤ} {Bp : ℕ} (hBp : 0 < Bp) {Ca : ℝ}
    (ha : ∀ l ≤ s, |(a l : ℝ)| ≤ Ca) (has : 0 < a s) {x : ℝ} (hx : 1 + 2 * s * Ca ≤ x) :
    x ^ s / (2 * Bp) ≤ csmp2PolyR s a Bp x := by
  unfold csmp2PolyR
  have hB : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hCa : 0 ≤ Ca := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  rw [Finset.sum_range_succ, div_le_div_iff₀ (by positivity) hB]
  have hlow : -(s * Ca * x ^ (s - 1)) ≤ ∑ l ∈ Finset.range s, (a l : ℝ) * x ^ l := by
    have : ∀ l ∈ Finset.range s, -(Ca * x ^ (s - 1)) ≤ (a l : ℝ) * x ^ l := by
      intro l hl
      have hl' : l < s := Finset.mem_range.mp hl
      have h1 : |(a l : ℝ) * x ^ l| ≤ Ca * x ^ (s - 1) := by
        rw [abs_mul, abs_pow, abs_of_nonneg hx0]
        exact mul_le_mul (ha l hl'.le) (pow_le_pow_right₀ hx1 (by omega)) (by positivity) hCa
      linarith [neg_abs_le ((a l : ℝ) * x ^ l)]
    have h2 := Finset.sum_le_sum this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have has1 : (1 : ℝ) ≤ a s := by exact_mod_cast has
  have hxs : x ^ s = x * x ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hxs0 : 0 ≤ x ^ (s - 1) := by positivity
  have h1 : 2 * s * Ca * x ^ (s - 1) ≤ x ^ s := by
    rw [hxs]; exact mul_le_mul_of_nonneg_right (by linarith) hxs0
  have h2 : x ^ s ≤ (a s : ℝ) * x ^ s := le_mul_of_one_le_left (by positivity) has1
  nlinarith

/-- Paper: c:arithmetic-sampling, case (B): the deep label `J_-`. For `0 < ρ < 1`, `W ≥ 1`,
`0 < T ≤ Z` with `H W ≤ log(Z/T)/log(1/ρ) ≤ M W` there is `H ≤ J ≤ M` with
`T ≤ ρ^{JW} Z ≤ T ρ^{−W}`. -/
theorem cnegT_Jm {ρ Z T : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {W H M : ℕ} (hW : 1 ≤ W)
    (hT : 0 < T) (hZ : 0 < Z)
    (hH : ((H * W : ℕ) : ℝ) ≤ Real.log (Z / T) / Real.log (1 / ρ))
    (hM : Real.log (Z / T) / Real.log (1 / ρ) ≤ ((M * W : ℕ) : ℝ)) :
    ∃ J : ℕ, H ≤ J ∧ J ≤ M ∧ T ≤ ρ ^ (J * W) * Z ∧ ρ ^ (J * W) * Z ≤ T * (1 / ρ) ^ W := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hl : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  set ℓ := Real.log (Z / T) / Real.log (1 / ρ) with hℓ
  set t := ℓ / W with ht
  have htH : (H : ℝ) ≤ t := by
    rw [ht, le_div_iff₀ hW0]; push_cast at hH; linarith
  have htM : t ≤ (M : ℝ) := by
    rw [ht, div_le_iff₀ hW0]; push_cast at hM; linarith
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) htH
  refine ⟨⌊t⌋₊, Nat.le_floor htH, Nat.floor_le_of_le htM, ?_, ?_⟩
  · -- `(1/ρ)^{JW} ≤ Z/T`
    have h1 : ((⌊t⌋₊ * W : ℕ) : ℝ) ≤ ℓ := by
      have := mul_le_mul_of_nonneg_right (Nat.floor_le ht0) hW0.le
      rw [ht, div_mul_cancel₀ _ hW0.ne'] at this
      push_cast; linarith
    have h2 : (1 / ρ) ^ (⌊t⌋₊ * W) ≤ Z / T := by
      rw [← Real.rpow_natCast]
      calc (1 / ρ) ^ (((⌊t⌋₊ * W : ℕ) : ℝ)) ≤ (1 / ρ) ^ ℓ :=
            Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hρ0]; linarith) h1
        _ = Z / T := by
            rw [hℓ, Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hl.ne',
              Real.exp_log (by positivity)]
    have h3 : (1 / ρ) ^ (⌊t⌋₊ * W) * ρ ^ (⌊t⌋₊ * W) = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hρ0.ne', one_pow]
    have hp : 0 < ρ ^ (⌊t⌋₊ * W) := pow_pos hρ0 _
    rw [le_div_iff₀ hT] at h2
    nlinarith
  · have h1 : ℓ ≤ (((⌊t⌋₊ + 1) * W : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le hW0.le
      rw [ht, div_mul_cancel₀ _ hW0.ne'] at this
      push_cast; linarith
    have h2 : Z / T ≤ (1 / ρ) ^ ((⌊t⌋₊ + 1) * W) := by
      rw [← Real.rpow_natCast]
      calc Z / T = (1 / ρ) ^ ℓ := by
            rw [hℓ, Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hl.ne',
              Real.exp_log (by positivity)]
        _ ≤ (1 / ρ) ^ ((((⌊t⌋₊ + 1) * W : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hρ0]; linarith) h1
    have e : (1 / ρ) ^ ((⌊t⌋₊ + 1) * W) = (1 / ρ) ^ (⌊t⌋₊ * W) * (1 / ρ) ^ W := by
      rw [← pow_add]; congr 1; ring
    have h3 : (1 / ρ) ^ (⌊t⌋₊ * W) * ρ ^ (⌊t⌋₊ * W) = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hρ0.ne', one_pow]
    rw [div_le_iff₀ hT, e] at h2
    have hp : 0 < ρ ^ (⌊t⌋₊ * W) := pow_pos hρ0 _
    have hq : 0 < (1 / ρ) ^ W := pow_pos (by positivity) _
    calc ρ ^ (⌊t⌋₊ * W) * Z ≤ ρ ^ (⌊t⌋₊ * W) * ((1 / ρ) ^ (⌊t⌋₊ * W) * (1 / ρ) ^ W * T) :=
          mul_le_mul_of_nonneg_left h2 hp.le
      _ = ((1 / ρ) ^ (⌊t⌋₊ * W) * ρ ^ (⌊t⌋₊ * W)) * (T * (1 / ρ) ^ W) := by ring
      _ = T * (1 / ρ) ^ W := by rw [h3, one_mul]

/-- The frozen-index error. -/
theorem cnegT_T4 {Y N wm UG CUG nS d K0 ζ τ a e : ℝ} (hY : 1 ≤ Y) (hN : N = Y ^ ζ)
    (hζ : 0 ≤ ζ) (hwm0 : 0 ≤ wm) (hwm : wm + 1 ≤ 3 * N ^ (3 : ℝ) * Y ^ (2 * τ))
    (hUG0 : 0 ≤ UG) (hUG : UG ≤ CUG * Y ^ a * N ^ e) (hnS : 0 ≤ nS) (hd : 0 ≤ d)
    (hCUG : 0 ≤ CUG) (ha : 0 ≤ a) (he : 0 ≤ e) (hK0 : 0 ≤ K0)
    (hexp : ζ * (K0 + 3 + e) + 2 * τ + a ≤ 1 / 2) :
    N ^ K0 * (1 * nS * (wm * (d * (UG + 1)))) / Y ≤
      3 * nS * d * (CUG + 1) * Y ^ (-(1 / 2 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY hζ
  have hN0 : 0 < N := by linarith
  have hYa : 1 ≤ Y ^ a := Real.one_le_rpow hY ha
  have hNe : 1 ≤ N ^ e := Real.one_le_rpow hN1 he
  have hP1 : 1 ≤ Y ^ a * N ^ e := one_le_mul_of_one_le_of_one_le hYa hNe
  have hfac : UG + 1 ≤ (CUG + 1) * (Y ^ a * N ^ e) := by nlinarith
  have hNK : 0 ≤ N ^ K0 := Real.rpow_nonneg hN0.le _
  have hwm' : wm ≤ 3 * N ^ (3 : ℝ) * Y ^ (2 * τ) := by linarith
  have hmain : N ^ K0 * (wm * (UG + 1)) ≤
      3 * (CUG + 1) * (N ^ (K0 + 3 + e) * Y ^ (2 * τ + a)) := by
    have e1 : N ^ (K0 + 3 + e) = N ^ K0 * N ^ (3 : ℝ) * N ^ e := by
      rw [Real.rpow_add hN0, Real.rpow_add hN0]
    have e2 : Y ^ (2 * τ + a) = Y ^ (2 * τ) * Y ^ a := Real.rpow_add hY0 _ _
    rw [e1, e2]
    calc N ^ K0 * (wm * (UG + 1))
        ≤ N ^ K0 * ((3 * N ^ (3 : ℝ) * Y ^ (2 * τ)) * ((CUG + 1) * (Y ^ a * N ^ e))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hwm' hfac (by linarith) (by positivity)) hNK
      _ = _ := by ring
  have hexpY : N ^ (K0 + 3 + e) * Y ^ (2 * τ + a) ≤ Y * Y ^ (-(1 / 2 : ℝ)) := by
    rw [hN, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    calc Y ^ (ζ * (K0 + 3 + e) + (2 * τ + a)) ≤ Y ^ (1 + -(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y * Y ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_add hY0, Real.rpow_one]
  have hC : 0 ≤ 3 * (CUG + 1) := by positivity
  rw [div_le_iff₀ hY0]
  calc N ^ K0 * (1 * nS * (wm * (d * (UG + 1))))
      = nS * d * (N ^ K0 * (wm * (UG + 1))) := by ring
    _ ≤ nS * d * (3 * (CUG + 1) * (N ^ (K0 + 3 + e) * Y ^ (2 * τ + a))) :=
        mul_le_mul_of_nonneg_left hmain (mul_nonneg hnS hd)
    _ ≤ nS * d * (3 * (CUG + 1) * (Y * Y ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpY hC) (mul_nonneg hnS hd)
    _ = 3 * nS * d * (CUG + 1) * Y ^ (-(1 / 2 : ℝ)) * Y := by ring

end

end GelfondSarnak.PisotNumeration
