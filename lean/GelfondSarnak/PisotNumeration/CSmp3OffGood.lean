import GelfondSarnak.PisotNumeration.CSmp3OffDom
import GelfondSarnak.PisotNumeration.CSmp3PolyMean
import GelfondSarnak.PisotNumeration.CSmp3RootLead
import GelfondSarnak.PisotNumeration.CSepParams

/-!
# The dominating offset law is Fourier-good

Paper, proof of Proposition `c:arithmetic-sampling`, the original offsets: "Require its
multiples by `1 ≤ u ≤ N^υ` to have distance at least `N^{−1/2}` for every `0 < |ℓ| ≤ Q^{η_*}`.
… Differencing in `y` … gives character means `O(Q^{−10})` on the whole `[Y, 2Y)`."

The character `k` of the offset law (`csmp3OffLaw`) at `z` is `e(θ_k(R_{gj}(z) − R_{gj_*}(z)))`
with `θ_k = −c^{−1}β^{−R_*}ξ(k)`; the phase is a polynomial of degree `s − 1` with leading
coefficient `csmp3OffCoef = θ_k (a_s/B_p) s m_g^{s−1}(j − j_*)`.

* `csmp3OffSep`: the separation condition (all multiples `q ≤ (s−1)! N^{b(s−2)}` of the leading
  coefficient at distance `≥ N^{−1/2}` from `ℤ`, for all `0 < ‖k‖ ≤ Q^{η_*}`), with the
  difference exponent `b = csmp3BOff s = κ_s/(4s)`.
* `csmp3_offLaw_good`: under the separation condition, for `L ≥ N²`, `ε ≤ csmp3EpsOff s` and
  `C_F ≥ 1`, the offset law is Fourier-good (`CSampFourierGood`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Filter Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The difference exponent `b = κ_s/(4s)` of the offset Weyl step. -/
def csmp3BOff (s : ℕ) : ℝ := csmp3Kappa s / (4 * s)

/-- The admissible range of `ε` for the offsets: `ε ≤ κ_s/(40 s 2^s)`. -/
def csmp3EpsOff (s : ℕ) : ℝ := csmp3Kappa s / (40 * s * 2 ^ s)

theorem csmp3BOff_pos {s : ℕ} (hs : 1 ≤ s) : 0 < csmp3BOff s := by
  unfold csmp3BOff
  have := csmp3Kappa_pos hs
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  positivity

theorem csmp3BOff_le {s : ℕ} (hs : 1 ≤ s) : csmp3BOff s ≤ 1 / 100 := by
  unfold csmp3BOff
  have h1 := csmp3Kappa_le hs
  have h2 := csmp3Kappa_pos hs
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The leading coefficient of the `k`-th offset phase. -/
def csmp3OffCoef (c : ℝ) {sh : CSampLocalShape β} (ε N : ℝ) (pp : CSmp2Poly sh)
    (j : Fin sh.nS) (k : Fin (dimP β) → ℤ) : ℝ :=
  ((-(1 / c) / β ^ csampRstar β ε N) * xiF β k) *
    ((pp.a sh.s : ℝ) / pp.Bp * sh.s * (pp.mm sh.g₀ : ℝ) ^ (sh.s - 1) *
      ((pp.jj j : ℝ) - pp.jj sh.jstar))

/-- The separation condition of the offset Weyl step. -/
def csmp3OffSep (c : ℝ) {sh : CSampLocalShape β} (ε N : ℝ) (pp : CSmp2Poly sh)
    (j : Fin sh.nS) : Prop :=
  ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
    ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (sh.s - 1).factorial * N ^ (csmp3BOff sh.s * ((sh.s - 1 - 1 : ℕ) : ℝ)) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (q * csmp3OffCoef c ε N pp j k)

/-- The character `k` on `q_b(t)`. -/
theorem csmp3_cupRow_csampPt (c : ℝ) (b : ℕ) (t : ℝ) (k : Fin (dimP β) → ℤ) :
    cupRow k (csampPt β c b t) = t * ((-(1 / c) / β ^ b) * xiF β k) := by
  unfold cupRow csampPt physPoint xiF
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The phase polynomial of the `k`-th character of the offset law. -/
def csmp3OffPhase (c : ℝ) {sh : CSampLocalShape β} (ε N : ℝ) (pp : CSmp2Poly sh)
    (j : Fin sh.nS) (k : Fin (dimP β) → ℤ) : ℝ[X] :=
  C ((-(1 / c) / β ^ csampRstar β ε N) * xiF β k) *
    csmp3OffP sh.s pp.a pp.Bp (pp.mm sh.g₀) (pp.jj j) (pp.jj sh.jstar) (pp.bsh (pp.jj j))
      (pp.bsh (pp.jj sh.jstar))

theorem csmp3OffPhase_eval (c : ℝ) {sh : CSampLocalShape β} (ε N : ℝ) (pp : CSmp2Poly sh)
    (j : Fin sh.nS) (k : Fin (dimP β) → ℤ) (z : ℝ) :
    (csmp3OffPhase c ε N pp j k).eval z =
      cupRow k (csampPt β c (csampRstar β ε N) (csmp3OffF pp j z)) := by
  rw [csmp3_cupRow_csampPt, csmp3OffPhase, eval_mul, eval_C, csmp3OffP_eval]
  unfold csmp3OffF
  ring

theorem csmp3OffPhase_natDegree (c : ℝ) {sh : CSampLocalShape β} (hs : 2 ≤ sh.s) (ε N : ℝ)
    (pp : CSmp2Poly sh) (j : Fin sh.nS) (k : Fin (dimP β) → ℤ) :
    (csmp3OffPhase c ε N pp j k).natDegree ≤ sh.s - 1 :=
  (natDegree_C_mul_le _ _).trans (csmp3OffP_natDegree hs _ _ _ _ _ _ _)

theorem csmp3OffPhase_coeff (c : ℝ) {sh : CSampLocalShape β} (hs : 2 ≤ sh.s) (ε N : ℝ)
    (pp : CSmp2Poly sh) (j : Fin sh.nS) (k : Fin (dimP β) → ℤ) :
    (csmp3OffPhase c ε N pp j k).coeff (sh.s - 1) = csmp3OffCoef c ε N pp j k := by
  rw [csmp3OffPhase, coeff_C_mul, csmp3OffP_coeff hs, csmp3OffCoef]

/-- Paper: c:arithmetic-sampling, test 4: the offset law is Fourier-good. -/
theorem csmp3_offLaw_good (hP : IsPisot β) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (hεs : ε ≤ csmp3EpsOff s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (c : Fld β) (sh : CSampLocalShape β), sh.s = s →
      1 ≤ sh.CF → ∀ (pp : CSmp2Poly sh) (j : Fin sh.nS), csmp3OffSep (c : ℝ) ε N pp j →
      ∀ (A₀ : ℤ) (L : ℕ), N ^ (2 : ℝ) ≤ L →
        CSampFourierGood sh ε N (csmp3OffLaw c ε N pp j A₀ L) := by
  have hs1 : 1 ≤ s - 1 := by omega
  have hb := csmp3BOff_pos (s := s) (by omega)
  have hb1 := csmp3BOff_le (s := s) (by omega)
  obtain ⟨N₁, hN₁1, hmean⟩ := csmp3_poly_mean hs1 hb hb1
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  refine ⟨max N₁ N₂, fun N hN c sh hsh hCF pp j hsep A₀ L hL => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₁1 (le_trans (le_max_left _ _) hN)
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, -, -, -, hQ1, hQN, -⟩ := hpow N (le_trans (le_max_right _ _) hN)
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := le_trans (Real.one_le_rpow hN1 (by norm_num)) hL
    exact_mod_cast this
  refine ⟨csmp3Unif_prob hL1 _, fun k hk hkQ => ?_⟩
  unfold csmp3OffLaw
  rw [csmp3Unif_fourier L A₀ (fun z => csampPt β (c : ℝ) (csampRstar β ε N)
    (csmp3OffF pp j (z : ℝ))) k]
  have hfun : (fun z : ℤ => e (cupRow k (csampPt β (c : ℝ) (csampRstar β ε N)
      (csmp3OffF pp j (z : ℝ))))) =
      fun z : ℤ => e ((csmp3OffPhase (c : ℝ) ε N pp j k).eval (z : ℝ)) := by
    funext z; rw [csmp3OffPhase_eval]
  rw [hfun]
  have hs2 : 2 ≤ sh.s := hsh ▸ hs
  have h := hmean N (le_trans (le_max_left _ _) hN) (csmp3OffPhase (c : ℝ) ε N pp j k)
    (hsh ▸ csmp3OffPhase_natDegree (c : ℝ) hs2 ε N pp j k) (by
      intro q hq1 hq
      rw [← hsh, csmp3OffPhase_coeff (c : ℝ) hs2]
      refine hsep k hk hkQ q hq1 ?_
      rw [hsh]
      convert hq using 3) L hL A₀
  refine h.trans ?_
  -- `N^{−b/2^{s−1}} ≤ Q^{−5} ≤ C_F Q^{−5}`
  have hQ0 : 0 < csampQ β ε N := by linarith
  have h5 : N ^ (-(csmp3BOff s / 2 ^ (s - 1))) ≤ csampQ β ε N ^ (-5 : ℝ) := by
    calc N ^ (-(csmp3BOff s / 2 ^ (s - 1))) ≤ N ^ (-(5 * ε)) := by
          refine Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg ?_)
          have hk := csmp3Kappa_pos (s := s) (by omega)
          have h2 : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hsr : (2 : ℝ) ≤ s := by exact_mod_cast hs
          unfold csmp3EpsOff at hεs
          unfold csmp3BOff
          rw [h2] at hεs
          rw [le_div_iff₀ (by positivity)]
          have : ε * (40 * s * (2 * 2 ^ (s - 1))) ≤ csmp3Kappa s := by
            rwa [le_div_iff₀ (by positivity)] at hεs
          rw [le_div_iff₀ (by positivity)]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (s - 1)]
      _ = (N ^ ε) ^ (-5 : ℝ) := by rw [← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ csampQ β ε N ^ (-5 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hQ0 hQN (by norm_num)
  have hQ5 : 0 ≤ csampQ β ε N ^ (-5 : ℝ) := by positivity
  calc N ^ (-(csmp3BOff s / 2 ^ (s - 1))) ≤ csampQ β ε N ^ (-5 : ℝ) := h5
    _ ≤ sh.CF * csampQ β ε N ^ (-5 : ℝ) := le_mul_of_one_le_left hQ5 hCF

end GelfondSarnak.PisotNumeration
