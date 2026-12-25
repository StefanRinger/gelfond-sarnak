import GelfondSarnak.PisotNumeration.CSmp4Affine
import GelfondSarnak.PisotNumeration.CNegDefs

/-!
# Case (B) sampling: the affine test at the negative heights

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests", case (B):
`c:pisot-affine` at the negative heights `−j`, `0 ≤ j ≤ H_- W`. The point at height `−j` is
`p_{-j}(z) = A^j p_0(z)` and `w_{-j} = A^j w_0` (`c = 1`), so the affine error at height `−j`
is `A^j` applied to the affine error at height `0`; its distance to `ℤ^d` is at most
`d · C β^j` times the largest distance at height `0`. The height-`0` errors are bounded by the
bracket estimate of `csmp2_affine_test` with the full exponent `A` of the weight
(`cnegT_affine0`), which gives `N^{2+3ε+1/1000−A}`; with `β^{H_- W} ≤ N^{1/ν} Q^4` this is at most
`N^{-5}` once `A ≥ 8 + 1/ν` (`cnegT_affine_typeI`, `cnegT_affine_typeII`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cnegT_distZ_le_int (t : ℝ) (k : ℤ) : distZ t ≤ |t - k| := round_le t k

theorem cnegT_distZ_zero : distZ 0 = 0 := by simp [distZ]

theorem cnegT_distZ_add (s t : ℝ) : distZ (s + t) ≤ distZ s + distZ t := by
  refine (cnegT_distZ_le_int (s + t) (round s + round t)).trans ?_
  push_cast
  rw [show s + t - ((round s : ℝ) + round t) = (s - round s) + (t - round t) by ring]
  exact abs_add_le _ _

theorem cnegT_distZ_zmul (n : ℤ) (t : ℝ) : distZ (n * t) ≤ |(n : ℝ)| * distZ t := by
  refine (cnegT_distZ_le_int (n * t) (n * round t)).trans ?_
  push_cast
  rw [show (n : ℝ) * t - n * round t = n * (t - round t) by ring, abs_mul]
  rfl

/-- `‖∑ a_k e_k‖ ≤ ∑ |a_k| ‖e_k‖` for integers `a_k`. -/
theorem cnegT_distZ_sum {n : ℕ} (a : Fin n → ℤ) (e : Fin n → ℝ) :
    distZ (∑ k, (a k : ℝ) * e k) ≤ ∑ k, |(a k : ℝ)| * distZ (e k) :=
  (Finset.le_sum_of_subadditive distZ cnegT_distZ_zero.le cnegT_distZ_add _ _).trans
    (Finset.sum_le_sum fun _ _ => cnegT_distZ_zmul _ _)

/-- `A^j l = Amul^j l`. -/
theorem cnegT_Apow_mulVec (j : ℕ) (l : Fin (dimP β) → ℝ) :
    ((calgA β ^ j).map (fun z : ℤ => (z : ℝ))) *ᵥ l = Amul^[j] l := by
  induction j generalizing l with
  | zero =>
    rw [pow_zero, show ((1 : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ).map
      (fun z : ℤ => (z : ℝ))) = 1 from (Int.castRingHom ℝ).mapMatrix.map_one, Matrix.one_mulVec]
    rfl
  | succ j ih =>
    rw [pow_succ, show ((calgA β ^ j * calgA β).map (fun z : ℤ => (z : ℝ))) =
      (calgA β ^ j).map (fun z : ℤ => (z : ℝ)) * (calgA β).map (fun z : ℤ => (z : ℝ)) from
      (Int.castRingHom ℝ).mapMatrix.map_mul _ _, ← Matrix.mulVec_mulVec, calgA_map_mulVec, ih,
      Function.iterate_succ_apply]

/-- `p_{-j}(x) = A^j p_0(x)`. -/
theorem cnegT_cnegPt_eq (jj : ℕ) (x : ℝ) :
    cnegPt β jj x =
      ((calgA β ^ jj).map (fun z : ℤ => (z : ℝ))) *ᵥ csampPt β ((1 : Fld β) : ℝ) 0 x := by
  have h1 : ((1 : Fld β) : ℝ) = 1 := by simp
  rw [cnegT_Apow_mulVec, csampPt, Amul_iterate_physPoint, cnegPt, h1, div_one, pow_zero,
    div_one]
  congr 1
  ring

/-- `w_0 = N_β^{M₀} B` (`c = 1`). -/
theorem cnegT_calgW_zero (M₀ : ℕ) :
    calgW (1 : Fld β) M₀ 0 = ((calgNβ β : ℤ) ^ M₀) • calgB (1 : Fld β) := by
  rw [calgW, Nat.sub_zero, pow_zero, Matrix.one_mul]

/-- `w_{-j} = A^j w_0`. -/
theorem cnegT_cnegW_eq (M₀ jj : ℕ) : cnegW β M₀ jj = calgA β ^ jj * calgW (1 : Fld β) M₀ 0 := by
  rw [cnegT_calgW_zero, cnegW, Matrix.mul_smul]

theorem cnegT_cnegWv_eq (M₀ jj : ℕ) (v : Fin (dimP β - 1) → ℝ) :
    cnegWv β M₀ jj v =
      ((calgA β ^ jj).map (fun z : ℤ => (z : ℝ))) *ᵥ csampWv β (1 : Fld β) M₀ 0 v := by
  rw [cnegWv, csampWv, Matrix.mulVec_mulVec, cnegT_cnegW_eq,
    show ((calgA β ^ jj * calgW (1 : Fld β) M₀ 0).map (fun z : ℤ => (z : ℝ))) =
      (calgA β ^ jj).map (fun z : ℤ => (z : ℝ)) *
        (calgW (1 : Fld β) M₀ 0).map (fun z : ℤ => (z : ℝ)) from
      Matrix.map_mul (f := Int.castRingHom ℝ)]

/-- The affine error at height `−j` is `A^j` applied to the affine error at height `0`. -/
theorem cnegT_neg_affine_eq (M₀ jj : ℕ) (x x' t : ℝ) (v : Fin (dimP β - 1) → ℝ)
    (m : Fin (dimP β)) :
    cnegPt β jj x' m - cnegPt β jj x m - cnegWv β M₀ jj v m * t =
      ∑ k, ((calgA β ^ jj) m k : ℝ) * (csampPt β ((1 : Fld β) : ℝ) 0 x' k -
        csampPt β ((1 : Fld β) : ℝ) 0 x k - csampWv β (1 : Fld β) M₀ 0 v k * t) := by
  rw [cnegT_cnegPt_eq, cnegT_cnegPt_eq, cnegT_cnegWv_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Paper: c:arithmetic-sampling, case (B): `c:pisot-affine` at the negative heights from a
bound `δ` of the affine errors at height `0`, with `d C β^{H_- W} δ ≤ N^{-5}`. -/
theorem cnegT_affine_lift (hP : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {sh : CSampLocalShape β} (ε N : ℝ) (D : CSampLocalDatum sh) {δ : ℝ},
      0 ≤ δ →
      (∀ (i : Fin sh.ng) (j : Fin sh.nS) (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 →
        |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) → ∀ m : Fin (dimP β),
          distZ (csampPt β ((1 : Fld β) : ℝ) 0 ((D.P i j).eval ((z : ℝ) + (D.step : ℝ) * t)) m -
            csampPt β ((1 : Fld β) : ℝ) 0 ((D.P i j).eval (z : ℝ)) m -
            csampWv β (1 : Fld β) (csampM0 β ε N) 0 (D.vel i) m * t) ≤ δ) →
      (dimP β : ℝ) * C * β ^ (cnegHm β ε N * csampW β ε N) * δ ≤ N ^ (-5 : ℝ) →
      CNegAffineTest sh ε N D := by
  obtain ⟨C, hC, hent⟩ := calgA_pow_entry_le hP
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  refine ⟨C, hC, fun {sh} ε N D δ hδ hb hnum => ?_⟩
  intro i j z t hz ht jj hjj m
  rw [cnegT_neg_affine_eq]
  refine (cnegT_distZ_sum _ _).trans ?_
  have hβj : β ^ jj ≤ β ^ (cnegHm β ε N * csampW β ε N) := pow_le_pow_right₀ hβ1.le hjj
  calc _ ≤ ∑ _k : Fin (dimP β), C * β ^ (cnegHm β ε N * csampW β ε N) * δ :=
        Finset.sum_le_sum fun k _ => mul_le_mul ((hent jj m k).1.trans
          (mul_le_mul_of_nonneg_left hβj hC.le)) (hb i j z t hz ht k) (abs_nonneg _)
          (by positivity)
    _ = (dimP β : ℝ) * C * β ^ (cnegHm β ε N * csampW β ε N) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ N ^ (-5 : ℝ) := hnum

/-!
# Case (B) sampling: the affine test at the negative heights for the data

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests", case (B).

* `cnegT_affine0`: the height-`0` affine error of the sampled datum is at most the bracket
  bound `(s+1)^4 C_a 48^s J^s W_b M_f N^{1−A}` (the proof of `csmp2_affine_test`, with the
  exponent `A` of the weight kept);
* `cnegT_beta_HmW`: `β^{H_- W} ≤ N^{1/ν} Q^4`;
* `cnegT_affine_ev`, `cnegT_affine_typeI`, `cnegT_affine_typeII`: `c:pisot-affine` at the
  negative heights on every atom of positive weight, once `A ≥ 8 + 1/ν` (in the sampling
  `A = A_2 = 1000 A_1 (s+1)`).
-/

section
open GelfondSarnak.Pisot Filter

/-- Paper: c:arithmetic-sampling, test 2 at height `0` with the full bracket bound. -/
theorem cnegT_affine0 (c : Fld β) (hβ0 : β ≠ 0) {sh : CSampLocalShape β}
    (pp : CSmp2Poly sh) (ε N : ℝ) (y : ℤ) (u : ℕ) (hu : 1 ≤ u)
    (hD : pp.Dst = pp.Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N))
    {A : ℕ} (hA : 3 ≤ A) (hN : 1 ≤ N) (hT : (csampT β ε N : ℝ) ≤ N)
    (hDN : (pp.Dst : ℝ) ≤ N ^ 2) {J Ca Wb Mf : ℝ} (hJ : 1 ≤ J) (hj : ∀ j, (pp.jj j : ℝ) ≤ J)
    (ha : ∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca)
    (hW : ∀ m, ∑ k, |(calgW c (csampM0 β ε N) 0 m k : ℝ)| ≤ Wb) (hMf : 0 ≤ Mf)
    (hnear : ∀ i, ∀ p ∈ (csmp2Ix sh.s).erase (csmp2I0 sh.s), p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ k,
        circleNorm (csmp2Br (csampAlpha β) (pp.mm i) y u p k) ≤
          Mf * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))))
    (i : Fin sh.ng) (j : Fin sh.nS) (z t : ℤ) (hz : |(z : ℝ)| ≤ 2 * N ^ 2)
    (ht : |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ)) (m : Fin (dimP β)) :
    distZ (csampPt β (c : ℝ) 0 (((csmp2Datum pp y u hu).P i j).eval
        ((z : ℝ) + ((csmp2Datum pp y u hu).step : ℝ) * t)) m -
      csampPt β (c : ℝ) 0 (((csmp2Datum pp y u hu).P i j).eval (z : ℝ)) m -
      csampWv β c (csampM0 β ε N) 0 ((csmp2Datum pp y u hu).vel i) m * t) ≤
      (sh.s + 1 : ℝ) ^ 4 * (Ca * 48 ^ sh.s * J ^ sh.s * Wb * Mf * N ^ (1 - (A : ℝ))) := by
  have hb : 0 ≤ csampM0 β ε N := Nat.zero_le _
  set E : ℕ := calgL0 c * calgNβ β ^ csampM0 β ε N with hE
  have hπ : ∀ i', (E : ℝ) * physPoint β (-1 / ((c : ℝ) * β ^ 0)) i' =
      (csmp2Vb c (csampM0 β ε N) 0 i' : ℝ) +
        ∑ k, (calgW c (csampM0 β ε N) 0 i' k : ℝ) * csampAlpha β k := fun i' => by
    rw [hE, csmp2_qb_decomp c hβ0 hb i']
    rfl
  have hcore := csmp2_affine_core sh.s sh.s_pos pp.a pp.Bp_pos E (csampAlpha β)
    (calgW c (csampM0 β ε N) 0) (csmp2Vb c (csampM0 β ε N) 0) _ hπ (pp.mm i) (pp.jj j) y z u t m
  have hbound := csmp2_affine_bound sh.s pp.a pp.Bp E (csampAlpha β)
    (calgW c (csampM0 β ε N) 0) (pp.mm i) (pp.jj j) y z u t m hA hN hz ht hT
    (by rw [← hD]; exact hDN) hJ
    (by rw [abs_of_nonneg (by positivity)]; exact hj j) ha (hW m) hMf (hnear i)
  rw [distZ, ← circleNorm_eq_abs_sub_round]
  refine le_trans (le_of_eq ?_) (hcore.trans hbound)
  congr 1
  simp only [csmp2Datum, csmp2_csampPt_eq, csmp2PolyX_eval, csmp2_csampWv_apply]
  have hsum : ∀ q : ℝ, ∑ x, (calgW c (csampM0 β ε N) 0 m x : ℝ) * (q * csampAlpha β x) =
      q * ∑ x, (calgW c (csampM0 β ε N) 0 m x : ℝ) * csampAlpha β x := fun q => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  simp only [hD, hE, hsum]
  push_cast
  ring_nf

/-- `β^{H_- W} = Q^{H_-} ≤ N^{1/ν} Q^4`. -/
theorem cnegT_beta_HmW (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      β ^ (cnegHm β ε N * csampW β ε N) ≤ N ^ (1 / csampNu β) * csampQ β ε N ^ 4 := by
  obtain ⟨N₀, hN₀1, hpow⟩ := csmp3_pow_facts hP hε 0
  refine ⟨N₀, hN₀1, fun N hN => ?_⟩
  obtain ⟨-, -, -, -, -, hQ1, -, -⟩ := hpow N hN
  have hν := csep_nu_pos hP hd
  have hN1 : 1 ≤ N := le_trans hN₀1 hN
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < csampQ β ε N := by linarith
  have hx0 : 0 ≤ Real.logb (csampQ β ε N) N / csampNu β :=
    div_nonneg (Real.logb_nonneg hQ1 hN1) hν.le
  have hpowQ : β ^ (cnegHm β ε N * csampW β ε N) = csampQ β ε N ^ (cnegHm β ε N) := by
    rw [pow_mul']; rfl
  rw [hpowQ, cnegHm, pow_add]
  have h1 : csampQ β ε N ^ ⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ ≤
      csampQ β ε N ^ (Real.logb (csampQ β ε N) N / csampNu β + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ1.le (Nat.ceil_lt_add_one hx0).le
  have h2 : csampQ β ε N ^ (Real.logb (csampQ β ε N) N / csampNu β + 1) =
      N ^ (1 / csampNu β) * csampQ β ε N := by
    rw [Real.rpow_add hQ0, Real.rpow_one, div_eq_mul_one_div, Real.rpow_mul hQ0.le,
      Real.rpow_logb hQ0 hQ1.ne' hN0]
  calc csampQ β ε N ^ ⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ * csampQ β ε N ^ 3
      ≤ (N ^ (1 / csampNu β) * csampQ β ε N) * csampQ β ε N ^ 3 := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = N ^ (1 / csampNu β) * csampQ β ε N ^ 4 := by ring

/-- Paper: c:arithmetic-sampling, case (B), test 2 at the negative heights for the sampled
datum, given the bracket bounds of the weight with `M_f ≤ N^{1/1000}` and `A ≥ 8 + 1/ν`. -/
theorem cnegT_affine_ev (hP : IsPisot β) (hd : 2 ≤ dimP β) {s : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * csampF2 β ≤ 1 / 2) (hε1 : ε ≤ 1 / 100) {A : ℕ} (hA : 8 + 1 / csampNu β ≤ A)
    (Bp : ℕ) {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        pp.Dst = pp.Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N) →
        (∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) →
      ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u) (Mf : ℝ), 0 ≤ Mf → Mf ≤ N ^ (1 / 1000 : ℝ) →
        (∀ i, ∀ p ∈ (csmp2Ix sh.s).erase (csmp2I0 sh.s), p.2.1 + 1 ≤ p.1 →
          p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ k,
            circleNorm (csmp2Br (csampAlpha β) (pp.mm i) y u p k) ≤
              Mf * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ)))) →
        CNegAffineTest sh ε N (csmp2Datum pp y u hu) := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hν := csep_nu_pos hP hd
  have hν' : 0 < 1 / csampNu β := one_div_pos.mpr hν
  obtain ⟨C, hC, hlift⟩ := cnegT_affine_lift hP
  obtain ⟨CW, hCW, hWb⟩ := csmp3_calgW_bound hP hd (1 : Fld β)
  obtain ⟨N₁, hN₁1, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₂, -, hHW⟩ := cnegT_beta_HmW hP hd hε
  have hA' : 8 + 1 / csampNu β ≤ (A : ℝ) := hA
  set K₁ : ℝ := (dimP β : ℝ) * C * ((s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * CW)) with hK₁
  have ev := (eventually_ge_atTop (max N₁ N₂)).and <|
    (csamp_ev_mul_le (2 * (Bp * calgL0 (1 : Fld β) : ℕ)) (p := 1 + 3 * ε) (q := 2)
      (by linarith)).and <|
    (csamp_ev_mul_le 2 (p := ε * csampF2 β) (q := 1) (by linarith)).and
    (csamp_ev_mul_le K₁ (p := 1 / csampNu β + 4 * ε + (1 + 3 * ε + 1 / 1000 + (1 - (A : ℝ))))
      (q := -5) (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN sh hsh pp hpB hD ha hj y u hu Mf hMf0 hMf
    hnear => ?_⟩
  obtain ⟨hNN, e1, e2, e3⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNN
  have hNN₂ : N₂ ≤ N := le_trans (le_max_right _ _) hNN
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  obtain ⟨-, -, -, -, -, hQ1, hQN, hM0⟩ := hpow N hNN₁
  have hQ0 : 0 < csampQ β ε N := by linarith
  have hQpow : ∀ n : ℕ, csampQ β ε N ^ n ≤ N ^ ((n : ℝ) * ε) := fun n => by
    calc csampQ β ε N ^ n ≤ (N ^ ε) ^ n := pow_le_pow_left₀ hQ0.le hQN n
      _ = N ^ ((n : ℝ) * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hβM : β ^ csampM0 β ε N ≤ N ^ (1 + 3 * ε) := by
    calc β ^ csampM0 β ε N ≤ N * csampQ β ε N ^ 3 := hM0
      _ ≤ N * N ^ ((3 : ℕ) * ε) := mul_le_mul_of_nonneg_left (hQpow 3) hN0.le
      _ = N ^ (1 + 3 * ε) := by
          rw [← Real.rpow_one_add' hN0.le (by positivity)]; norm_num
  have hT : (csampT β ε N : ℝ) ≤ N := by
    have := csmp3_T_le (β := β) hN0 hQ1 hQN
    rw [Real.rpow_one] at e2
    linarith
  have hDN : (pp.Dst : ℝ) ≤ N ^ 2 := by
    rw [hD, hpB]
    have hNβ := csep_Nbeta_lt hP hd
    have h1 : ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N ≤ β ^ csampM0 β ε N :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNβ.le _
    have h2 : ((Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N) : ℕ) : ℝ) =
        ((Bp * calgL0 (1 : Fld β) : ℕ) : ℝ) * ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N := by
      push_cast; ring
    rw [h2]
    have h3 : ((Bp * calgL0 (1 : Fld β) : ℕ) : ℝ) * ((calgNβ β : ℕ) : ℝ) ^ csampM0 β ε N ≤
        ((Bp * calgL0 (1 : Fld β) : ℕ) : ℝ) * N ^ (1 + 3 * ε) :=
      mul_le_mul_of_nonneg_left (h1.trans hβM) (Nat.cast_nonneg _)
    have h4 : N ^ (2 : ℝ) = N ^ 2 := Real.rpow_natCast N 2
    have h5 : 0 ≤ ((Bp * calgL0 (1 : Fld β) : ℕ) : ℝ) * N ^ (1 + 3 * ε) := by positivity
    rw [← h4]
    exact h3.trans (by linarith)
  have hW0 : ∀ m, ∑ k, |(calgW (1 : Fld β) (csampM0 β ε N) 0 m k : ℝ)| ≤
      CW * N ^ (1 + 3 * ε) := fun m =>
    (hWb _ 0 (Nat.zero_le _) m).trans (mul_le_mul_of_nonneg_left hβM hCW.le)
  have ha' : ∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ |Ca| := fun l hl => (ha l hl).trans (le_abs_self _)
  have hA3 : 3 ≤ A := by
    have : (3 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hJ0 : 0 ≤ J := by linarith
  refine hlift ε N (csmp2Datum pp y u hu) (by positivity) (fun i j z t hz ht m =>
    cnegT_affine0 (1 : Fld β) hβ0.ne' pp ε N y u hu hD hA3 hN1 hT hDN hJ hj ha' hW0 hMf0 hnear
      i j z t hz ht m) ?_
  rw [hsh]
  have hβH : β ^ (cnegHm β ε N * csampW β ε N) ≤ N ^ (1 / csampNu β + 4 * ε) := by
    refine (hHW N hNN₂).trans ?_
    rw [← hNa]
    exact mul_le_mul_of_nonneg_left (by simpa using hQpow 4) (by positivity)
  have hMN : Mf * N ^ (1 - (A : ℝ)) ≤ N ^ (1 / 1000 : ℝ) * N ^ (1 - (A : ℝ)) :=
    mul_le_mul_of_nonneg_right hMf (by positivity)
  have hK0 : 0 ≤ (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * CW) := by positivity
  have hδ : (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * (CW * N ^ (1 + 3 * ε)) * Mf *
      N ^ (1 - (A : ℝ))) ≤ (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * CW) *
        N ^ (1 + 3 * ε + 1 / 1000 + (1 - (A : ℝ))) := by
    have e : N ^ (1 + 3 * ε + 1 / 1000 + (1 - (A : ℝ))) =
        N ^ (1 + 3 * ε) * (N ^ (1 / 1000 : ℝ) * N ^ (1 - (A : ℝ))) := by
      rw [hNa, hNa]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_left hMN (mul_nonneg hK0 (Real.rpow_nonneg hN0.le (1 + 3 * ε)))
    calc _ = (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * CW) * N ^ (1 + 3 * ε) *
          (Mf * N ^ (1 - (A : ℝ))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hδ0 : 0 ≤ (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * (CW * N ^ (1 + 3 * ε)) * Mf *
      N ^ (1 - (A : ℝ))) := by positivity
  calc (dimP β : ℝ) * C * β ^ (cnegHm β ε N * csampW β ε N) *
        ((s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * (CW * N ^ (1 + 3 * ε)) * Mf *
          N ^ (1 - (A : ℝ))))
      ≤ (dimP β : ℝ) * C * N ^ (1 / csampNu β + 4 * ε) *
        ((s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * J ^ s * CW) *
          N ^ (1 + 3 * ε + 1 / 1000 + (1 - (A : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hβH (by positivity)) hδ hδ0 (by positivity)
    _ = K₁ * N ^ (1 / csampNu β + 4 * ε + (1 + 3 * ε + 1 / 1000 + (1 - (A : ℝ)))) := by
        rw [hK₁, ← hNa (1 / csampNu β + 4 * ε)]; ring
    _ ≤ N ^ (-5 : ℝ) := e3

/-- Paper: c:arithmetic-sampling, case (B), test 2 at the negative heights in Type I, on
every atom `(y, u)` of positive Type I weight. -/
theorem cnegT_affine_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) {s : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * csampF2 β ≤ 1 / 2) (hε1 : ε ≤ 1 / 100) {A : ℕ} (hA : 8 + 1 / csampNu β ≤ A)
    (Bp : ℕ) {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        pp.Dst = pp.Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N) →
        (∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) →
        (∀ i, |(pp.mm i : ℝ)| ^ s ≤ N ^ (1 / 1000 : ℝ)) →
      ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u),
        csampRowWeight 1 (dimP β - 1) s {s} 1 N A (csampAlpha β) (fun _ => (1 : ℤ))
          (y : ℝ) (u : ℤ) ≠ 0 →
        CNegAffineTest sh ε N (csmp2Datum pp y u hu) := by
  obtain ⟨N₀, hN₀1, hN₀⟩ := cnegT_affine_ev hP hd (s := s) hε hεF hε1 hA Bp (Ca := Ca) hJ
  refine ⟨N₀, hN₀1, fun N hN sh hsh pp hpB hD ha hj hmms y u hu hW => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₀1 hN
  refine hN₀ N hN sh hsh pp hpB hD ha hj y u hu (N ^ (1 / 1000 : ℝ)) (by positivity) le_rfl ?_
  intro i p hp h1 h2 h3 k
  have h := csmp2_near_typeI hN1 A (csampAlpha β) (pp.mm i) (pp.mm_ne i) y u hW p
    (by rw [hsh] at hp; exact hp) (by omega) h2 h3 k
  exact h.trans (mul_le_mul_of_nonneg_right (hmms i) (by positivity))

/-- Paper: c:arithmetic-sampling, case (B), test 2 at the negative heights in Type II, on
every atom `(y, u)` of positive Type II weight (multipliers of the datum, `lset = [1, s]`). -/
theorem cnegT_affine_typeII (hP : IsPisot β) (hd : 2 ≤ dimP β) {s : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * csampF2 β ≤ 1 / 2) (hε1 : ε ≤ 1 / 100) {A : ℕ} (hA : 8 + 1 / csampNu β ≤ A)
    (Bp : ℕ) {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        pp.Dst = pp.Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N) →
        (∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) →
      ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u),
        csampRowWeight sh.ng (dimP β - 1) s (Finset.Icc 1 s) 1 N A (csampAlpha β) pp.mm
          (y : ℝ) (u : ℤ) ≠ 0 →
        CNegAffineTest sh ε N (csmp2Datum pp y u hu) := by
  obtain ⟨N₀, hN₀1, hN₀⟩ := cnegT_affine_ev hP hd (s := s) hε hεF hε1 hA Bp (Ca := Ca) hJ
  refine ⟨N₀, hN₀1, fun N hN sh hsh pp hpB hD ha hj y u hu hW => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₀1 hN
  refine hN₀ N hN sh hsh pp hpB hD ha hj y u hu 1 zero_le_one
    (Real.one_le_rpow hN1 (by norm_num)) ?_
  intro i p hp h1 h2 h3 k
  exact csmp2_near_typeII (by linarith) A (csampAlpha β) pp.mm y u hW i p
    (by rw [hsh] at hp; exact hp) (by omega) h2 h3 k

end

end GelfondSarnak.PisotNumeration
