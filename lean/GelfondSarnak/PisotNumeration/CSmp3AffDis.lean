import GelfondSarnak.PisotNumeration.CSmp2Near
import GelfondSarnak.PisotNumeration.CSmp3Params
import GelfondSarnak.PisotNumeration.CSepRho

/-!
# The remaining hypotheses of the affine test

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests":
"All integer inputs there are nonnegative for large `Y`, since the translation of `y` is
`o(Y)`", "`D_* ≤ N^2` eventually", and the bound `O(N^{10A_1+1+4(l−r)−A_2(l−r)}) ≤ N^{−6}`.

The hypotheses `hT`, `hDN`, `hW`, `hnum`, `hval` of `csmp2_affine_test` are discharged here:
* `csmp3_calgW_bound`: `∑_k |(w_b)_{mk}| ≤ C β^{M_0}` for `b ≤ M_0` (from `N_β < β` and
  `calgAinvN_pow_mulVec_le`);
* `csmp3_poly_nonneg`: `P(x) ≥ 0` for `x ≥ 1 + s C_a` if `a_s ≥ 1`;
* `csmp3_affine_test`: test 2 for the sampled datum, for large `N`, under: `P` integer valued
  (`B_p ∣ ∑ a_l x^l` on `ℤ`), `a_s > 0`, multipliers `≥ 1`, `εF_2 ≤ 1/2`, `ε ≤ 1/100`,
  `A ≥ 10`, the weight-support brackets `hnear` with `M_f ≤ N^{1/1000}`, and a sample point
  `y ≥ 1 + sC_a + 2N² + 3D_*uT`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-separation (proof, last paragraph): the row sums of `w_b` are
`O(β^{M_0})`. -/
theorem csmp3_calgW_bound (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) :
    ∃ C : ℝ, 0 < C ∧ ∀ M₀ b : ℕ, b ≤ M₀ → ∀ m : Fin (dimP β),
      ∑ k, |(calgW c M₀ b m k : ℝ)| ≤ C * β ^ M₀ := by
  obtain ⟨C₀, hC₀, hent⟩ := calgA_pow_entry_le hP
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hNβ := csep_Nbeta_lt hP hd
  set SB : ℝ := ∑ k : Fin (dimP β - 1), ∑ i : Fin (dimP β), |(calgB c i k : ℝ)| with hSB
  have hSB0 : 0 ≤ SB := by positivity
  refine ⟨C₀ * SB + 1, by positivity, fun M₀ b hb m => ?_⟩
  have hentry : ∀ k, |(calgW c M₀ b m k : ℝ)| ≤
      β ^ M₀ * (C₀ * ∑ i, |(calgB c i k : ℝ)|) := by
    intro k
    have hw : (calgW c M₀ b m k : ℝ) = (calgNβ β : ℝ) ^ (M₀ - b) *
        ∑ i, ((calgAinvN β ^ b) m i : ℝ) * (calgB c i k : ℝ) := by
      simp only [calgW, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      push_cast; rfl
    rw [hw, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |∑ i, ((calgAinvN β ^ b) m i : ℝ) * (calgB c i k : ℝ)| ≤
        C₀ * β ^ b * ∑ i, |(calgB c i k : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hent b m i).2 (abs_nonneg _)
    have h2 : (calgNβ β : ℝ) ^ (M₀ - b) ≤ β ^ (M₀ - b) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNβ.le _
    calc (calgNβ β : ℝ) ^ (M₀ - b) * |∑ i, ((calgAinvN β ^ b) m i : ℝ) * (calgB c i k : ℝ)|
        ≤ β ^ (M₀ - b) * (C₀ * β ^ b * ∑ i, |(calgB c i k : ℝ)|) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = β ^ M₀ * (C₀ * ∑ i, |(calgB c i k : ℝ)|) := by
          rw [show β ^ M₀ = β ^ (M₀ - b) * β ^ b by rw [← pow_add, Nat.sub_add_cancel hb]]
          ring
  calc ∑ k, |(calgW c M₀ b m k : ℝ)| ≤ ∑ k, β ^ M₀ * (C₀ * ∑ i, |(calgB c i k : ℝ)|) :=
        Finset.sum_le_sum fun k _ => hentry k
    _ = β ^ M₀ * (C₀ * SB) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (C₀ * SB + 1) * β ^ M₀ := by nlinarith [pow_pos hβ0 M₀]

/-- A polynomial with positive integral leading coefficient is nonnegative for
`x ≥ 1 + sC_a`. -/
theorem csmp3_poly_nonneg {s : ℕ} (hs : 1 ≤ s) {a : ℕ → ℤ} {Bp : ℕ} {Ca : ℝ}
    (ha : ∀ l ≤ s, |(a l : ℝ)| ≤ Ca) (has : 0 < a s) {x : ℝ} (hx : 1 + s * Ca ≤ x) :
    0 ≤ csmp2PolyR s a Bp x := by
  unfold csmp2PolyR
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have hCa : 0 ≤ Ca := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hx1 : 1 ≤ x := by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hx0 : 0 ≤ x := by linarith
  rw [Finset.sum_range_succ]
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
  have : s * Ca * x ^ (s - 1) ≤ (a s : ℝ) * x ^ s := by
    rw [hxs]
    have h1 : (s : ℝ) * Ca ≤ x := by linarith
    calc s * Ca * x ^ (s - 1) ≤ x * x ^ (s - 1) := mul_le_mul_of_nonneg_right h1 hxs0
      _ ≤ (a s : ℝ) * (x * x ^ (s - 1)) := le_mul_of_one_le_left (by positivity) has1
  linarith

/-- Paper: c:arithmetic-sampling, test 2 (`c:pisot-affine`) for the sampled datum, with all
side conditions discharged except the weight-support brackets. -/
theorem csmp3_affine_test (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) (hεF : ε * csampF2 β ≤ 1 / 2) (hε1 : ε ≤ 1 / 100) {A : ℕ}
    (hA : 10 ≤ A) (Bp : ℕ) (hBp : 0 < Bp) {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        pp.Dst = pp.Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N) →
        (∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) →
        (∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l) →
        0 < pp.a sh.s → (∀ i, 1 ≤ pp.mm i) →
      ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u),
        1 + s * Ca + 2 * N ^ 2 + 3 * ((pp.Dst * u : ℕ) : ℝ) * csampT β ε N ≤ y →
      ∀ Mf : ℝ, 0 ≤ Mf → Mf ≤ N ^ (1 / 1000 : ℝ) →
        (∀ i, ∀ p ∈ (csmp2Ix sh.s).erase (csmp2I0 sh.s), p.2.1 + 1 ≤ p.1 →
          p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ k,
            circleNorm (csmp2Br (csampAlpha β) (pp.mm i) y u p k) ≤
              Mf * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ)))) →
        CSampAffineTest c sh ε N (csmp2Datum pp y u hu) := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨CW, hCW, hWb⟩ := csmp3_calgW_bound hP hd c
  obtain ⟨N₁, hN₁1, hpow⟩ := csmp3_pow_facts hP hε 0
  have hA' : (10 : ℝ) ≤ A := by exact_mod_cast hA
  set K₁ : ℝ := (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * CW) with hK₁
  have ev := (eventually_ge_atTop N₁).and <|
    (csamp_ev_mul_le (2 * (Bp * calgL0 c : ℕ)) (p := 1 + 3 * ε) (q := 2) (by linarith)).and <|
    (csamp_ev_mul_le 2 (p := ε * csampF2 β) (q := 1) (by linarith)).and
    (csamp_ev_mul_le K₁ (p := 1 + 3 * ε + 1 / 1000 + (1 - 10)) (q := -5) (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hsh pp hpB hD ha hj hint has hmm y u hu hy Mf hMf0 hMf hnear => ?_⟩
  obtain ⟨hNN₁, e1, e2, e3⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  obtain ⟨-, -, -, -, -, hQ1, hQN, hM0⟩ := hpow N hNN₁
  have hQ3 : csampQ β ε N ^ 3 ≤ N ^ (3 * ε) := by
    calc csampQ β ε N ^ 3 ≤ (N ^ ε) ^ 3 := pow_le_pow_left₀ (by linarith) hQN 3
      _ = N ^ (3 * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hβM : β ^ csampM0 β ε N ≤ N ^ (1 + 3 * ε) := by
    calc β ^ csampM0 β ε N ≤ N * csampQ β ε N ^ 3 := hM0
      _ ≤ N * N ^ (3 * ε) := mul_le_mul_of_nonneg_left hQ3 hN0.le
      _ = N ^ (1 + 3 * ε) := by rw [← Real.rpow_one_add' hN0.le (by linarith)]
  -- `T ≤ N`
  have hT : (csampT β ε N : ℝ) ≤ N := by
    have := csmp3_T_le (β := β) hN0 hQ1 hQN
    rw [Real.rpow_one] at e2
    linarith
  -- `D_* ≤ N²`
  have hDN : (pp.Dst : ℝ) ≤ N ^ 2 := by
    rw [hD, hpB]
    have hNβ := csep_Nbeta_lt hP hd
    have h1 : ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N ≤ β ^ csampM0 β ε N :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNβ.le _
    have h2 : ((Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N) : ℕ) : ℝ) =
        ((Bp * calgL0 c : ℕ) : ℝ) * ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N := by
      push_cast; ring
    rw [h2]
    have h3 : ((Bp * calgL0 c : ℕ) : ℝ) * ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N ≤
        ((Bp * calgL0 c : ℕ) : ℝ) * N ^ (1 + 3 * ε) :=
      mul_le_mul_of_nonneg_left (h1.trans hβM) (Nat.cast_nonneg _)
    have h4 : N ^ (2 : ℝ) = N ^ 2 := Real.rpow_natCast N 2
    have h5 : 0 ≤ ((Bp * calgL0 c : ℕ) : ℝ) * N ^ (1 + 3 * ε) := by positivity
    have h6 : ((Bp * calgL0 c : ℕ) : ℝ) * N ^ (1 + 3 * ε) ≤ N ^ (2 : ℝ) := by
      have : 2 * ((Bp * calgL0 c : ℕ) : ℝ) * N ^ (1 + 3 * ε) ≤ N ^ (2 : ℝ) := e1
      linarith
    rw [← h4]
    exact h3.trans h6
  have hWb' : ∀ b ≤ csampM0 β ε N, ∀ m, ∑ k, |(calgW c (csampM0 β ε N) b m k : ℝ)| ≤
      CW * N ^ (1 + 3 * ε) := fun b hb m =>
    (hWb _ b hb m).trans (mul_le_mul_of_nonneg_left hβM hCW.le)
  have ha' : ∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ |Ca| := fun l hl => (ha l hl).trans (le_abs_self _)
  refine csmp2_affine_test c hβ0.ne' pp ε N y u hu hD (by omega) hN1 hT hDN hJ hj ha' hWb' hMf0
    ?_ ?_ hnear
  · -- the numerical budget
    have hJs : J ^ sh.s = J ^ s := by rw [hsh]
    rw [hsh]
    have hNA : N ^ (1 - (A : ℝ)) ≤ N ^ (1 - 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpos : 0 ≤ (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s) := by positivity
    calc (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * (CW * N ^ (1 + 3 * ε)) * Mf *
          N ^ (1 - (A : ℝ)))
        ≤ (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * (CW * N ^ (1 + 3 * ε)) *
            N ^ (1 / 1000 : ℝ) * N ^ (1 - 10 : ℝ)) := by
          have hc0 : 0 ≤ |Ca| * 48 ^ s * J ^ s * (CW * N ^ (1 + 3 * ε)) := by positivity
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMf hc0) hNA (by positivity)
            (by positivity)
      _ = K₁ * N ^ (1 + 3 * ε + 1 / 1000 + (1 - 10)) := by
          have : N ^ (1 + 3 * ε + 1 / 1000 + (1 - 10)) =
              N ^ (1 + 3 * ε) * N ^ (1 / 1000 : ℝ) * N ^ (1 - 10 : ℝ) := by rw [hNa, hNa]
          rw [this, hK₁]; ring
      _ ≤ N ^ (-5 : ℝ) := e3
  · -- integrality and nonnegativity of the arguments
    intro i j z t hz ht
    set X : ℤ := pp.mm i * (y + (z + ((pp.Dst * u : ℕ) : ℤ) * t)) + pp.jj j with hX
    have hval : ((csmp2Datum pp y u hu).P i j).eval ((z : ℝ) + ((pp.Dst * u : ℕ) : ℝ) * t) =
        csmp2PolyR sh.s pp.a pp.Bp (X : ℝ) + pp.bsh (pp.jj j) := by
      simp only [csmp2Datum, csmp2PolyX_eval, hX]
      push_cast; ring_nf
    rw [hval]
    -- the argument is large
    have hw : 1 + s * Ca ≤ ((y + (z + ((pp.Dst * u : ℕ) : ℤ) * t) : ℤ) : ℝ) := by
      push_cast
      have h1 : -(3 * ((pp.Dst * u : ℕ) : ℝ) * csampT β ε N) ≤ ((pp.Dst * u : ℕ) : ℝ) * t := by
        have h2 : |((pp.Dst * u : ℕ) : ℝ) * t| ≤ ((pp.Dst * u : ℕ) : ℝ) * (3 * csampT β ε N) := by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
        have := neg_abs_le (((pp.Dst * u : ℕ) : ℝ) * t)
        push_cast at h2 this ⊢
        linarith
      have h3 := neg_abs_le (z : ℝ)
      push_cast at h1 hy
      linarith
    have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
    have hXbig : 1 + s * Ca ≤ (X : ℝ) := by
      rw [hX]; push_cast
      have hm1 : (1 : ℝ) ≤ pp.mm i := by exact_mod_cast hmm i
      have hw0 : (0 : ℝ) ≤ (y : ℝ) + ((z : ℝ) + ((pp.Dst : ℝ) * u) * t) := by
        push_cast at hw
        have := mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) hCa0
        linarith
      push_cast at hw
      have : ((y : ℝ) + ((z : ℝ) + ((pp.Dst : ℝ) * u) * t)) ≤
          (pp.mm i : ℝ) * ((y : ℝ) + ((z : ℝ) + ((pp.Dst : ℝ) * u) * t)) := by
        push_cast at hw0
        exact le_mul_of_one_le_left hw0 hm1
      have hj0 : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
      linarith
    have hnn := csmp3_poly_nonneg sh.s_pos ha' has (Bp := pp.Bp) (Ca := |Ca|) (x := (X : ℝ)) (by
      rw [abs_of_nonneg hCa0, hsh]; exact hXbig)
    obtain ⟨q, hq⟩ := hint X
    have hP : csmp2PolyR sh.s pp.a pp.Bp (X : ℝ) = q := by
      unfold csmp2PolyR
      rw [hpB]
      have hB0 : (Bp : ℝ) ≠ 0 := by exact_mod_cast hBp.ne'
      rw [div_eq_iff hB0]
      have := congrArg (fun z : ℤ => (z : ℝ)) hq
      push_cast at this
      rw [this]; ring
    rw [hP] at hnn ⊢
    have hq0 : 0 ≤ q := by exact_mod_cast hnn
    refine ⟨q.toNat + pp.bsh (pp.jj j), ?_⟩
    push_cast
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hq0).symm

end GelfondSarnak.PisotNumeration
