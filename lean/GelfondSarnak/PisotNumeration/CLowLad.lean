import GelfondSarnak.PisotNumeration.CLowLoc
import GelfondSarnak.PisotNumeration.CLocStatement
import GelfondSarnak.PisotNumeration.CAlgPow

/-!
# The frequencies of the ladder weights

Paper, c:pisot-lower-elimination (proof): "Its Fourier coefficient at `k` is
`O_a((1 + max_σ u_σ |ξ(k)^σ|)^{-a})` … its tail outside the anisotropic range in
Lemma c:pisot-separation(2) is `O(Q^{-20})`."

The ordinary weight uses the ladder rows `e_m A^j`, `j ≤ J` (`clowLad`). Every frequency
difference of the weight is an integral combination `∑ n_q e_{m_q} A^{j_q}` with `|n_q| ≤ D`;
since `ξ(e_m A^j) = β^j ξ(e_m)`, its real `ξ`-coordinate is `O(r J D β^J)` and its stable ones
are `O(r J D)` (`clow_lad_xi_bound`), and its coefficients are `O(r J D β^J)`
(`clow_lad_norm_bound`).

* `clow_dotR_csampWv`: `k · (w_b v) = (k w_b) · v`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The ladder rows `e_m A^j`, `j ≤ J`. -/
def clowLad (J : ℕ) (q : Fin (J + 1) × Fin (dimP β)) : Fin (dimP β) → ℤ :=
  clowRowA q.1 q.2

theorem clow_dotR_csampWv (c : Fld β) (M₀ b : ℕ) (k : Fin (dimP β) → ℤ)
    (v : Fin (dimP β - 1) → ℝ) :
    dotR k (csampWv β c M₀ b v) = csampRowW β c M₀ b k v := by
  unfold dotR csampWv csampRowW cupRow
  simp only [mulVec, dotProduct, vecMul, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem clow_calgXi_add (k l : Fin (dimP β) → ℤ) : calgXi β (k + l) = calgXi β k + calgXi β l := by
  unfold calgXi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]; push_cast; ring

theorem clow_calgXi_zero : calgXi β (0 : Fin (dimP β) → ℤ) = 0 := by
  unfold calgXi; simp

theorem clow_calgXi_sum {ι : Type} (s : Finset ι) (f : ι → Fin (dimP β) → ℤ) :
    calgXi β (∑ i ∈ s, f i) = ∑ i ∈ s, calgXi β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [clow_calgXi_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, clow_calgXi_add, ih]

theorem clow_calgXi_rowA (j : ℕ) (m : Fin (dimP β)) :
    calgXi β (clowRowA j m) = gen β ^ j * calgXi β (Pi.single m 1) := by
  unfold clowRowA
  exact calgXi_vecMul_pow _ _

/-- The difference of two weight frequencies along the ladder. -/
theorem clow_lad_freq_sub {D r J : ℕ} (a b : (Fin (J + 1) × Fin (dimP β)) × Fin r → Fin D) :
    clowFreq (clowLad (β := β) J) a - clowFreq (clowLad J) b =
      ∑ q, (((a q : ℕ) : ℤ) - ((b q : ℕ) : ℤ)) • clowLad J q.1 := by
  unfold clowFreq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sub_smul]

theorem clow_abs_sub_fin_le {D : ℕ} (x y : Fin D) :
    |(((x : ℕ) : ℤ) - ((y : ℕ) : ℤ) : ℝ)| ≤ D := by
  have hx := x.2
  have hy := y.2
  rw [abs_le]
  constructor
  · have : ((x : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
    have : ((y : ℕ) : ℝ) < D := by exact_mod_cast hy
    push_cast; linarith
  · have : ((y : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
    have : ((x : ℕ) : ℝ) < D := by exact_mod_cast hx
    push_cast; linarith

/-- Paper, c:pisot-lower-elimination (proof): the `ξ`-coordinates of the frequency
differences of the ladder weight. -/
theorem clow_lad_xi_bound (hP : IsPisot β) :
    ∃ Cξ : ℝ, 0 < Cξ ∧ ∀ (D r J : ℕ) (a b : (Fin (J + 1) × Fin (dimP β)) × Fin r → Fin D),
      |((calgXi β (clowFreq (clowLad J) a - clowFreq (clowLad J) b) : Fld β) : ℝ)| ≤
          r * ((J + 1) * dimP β) * D * Cξ * β ^ J ∧
        ∀ σ : Emb β, σ ≠ realEmb β →
          ‖σ (calgXi β (clowFreq (clowLad J) a - clowFreq (clowLad J) b))‖ ≤
            r * ((J + 1) * dimP β) * D * Cξ := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set Cξ : ℝ := 1 + ∑ m : Fin (dimP β), (|((calgXi β (Pi.single m 1) : Fld β) : ℝ)| +
    ∑ σ : Emb β, ‖σ (calgXi β (Pi.single m 1))‖) with hCξ
  have hCξ0 : 0 < Cξ := by positivity
  have hre : ∀ m : Fin (dimP β), |((calgXi β (Pi.single m 1) : Fld β) : ℝ)| ≤ Cξ := by
    intro m
    have h1 : |((calgXi β (Pi.single m 1) : Fld β) : ℝ)| ≤
        |((calgXi β (Pi.single m 1) : Fld β) : ℝ)| + ∑ σ : Emb β, ‖σ (calgXi β (Pi.single m 1))‖ :=
      le_add_of_nonneg_right (by positivity)
    have h2 := Finset.single_le_sum (f := fun m : Fin (dimP β) =>
      |((calgXi β (Pi.single m 1) : Fld β) : ℝ)| + ∑ σ : Emb β, ‖σ (calgXi β (Pi.single m 1))‖)
      (fun _ _ => by positivity) (Finset.mem_univ m)
    linarith
  have hst : ∀ (m : Fin (dimP β)) (σ : Emb β), ‖σ (calgXi β (Pi.single m 1))‖ ≤ Cξ := by
    intro m σ
    have h1 := Finset.single_le_sum (f := fun σ : Emb β => ‖σ (calgXi β (Pi.single m 1))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
    have h2 := Finset.single_le_sum (f := fun m : Fin (dimP β) =>
      |((calgXi β (Pi.single m 1) : Fld β) : ℝ)| + ∑ σ : Emb β, ‖σ (calgXi β (Pi.single m 1))‖)
      (fun _ _ => by positivity) (Finset.mem_univ m)
    linarith [abs_nonneg ((calgXi β (Pi.single m 1) : Fld β) : ℝ)]
  refine ⟨Cξ, hCξ0, fun D r J a b => ?_⟩
  have hcard : (Fintype.card ((Fin (J + 1) × Fin (dimP β)) × Fin r) : ℝ) =
      r * ((J + 1) * dimP β) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [clow_lad_freq_sub, clow_calgXi_sum]
  have hterm : ∀ q : (Fin (J + 1) × Fin (dimP β)) × Fin r,
      calgXi β ((((a q : ℕ) : ℤ) - ((b q : ℕ) : ℤ)) • clowLad J q.1) =
        ((((a q : ℕ) : ℤ) - ((b q : ℕ) : ℤ) : ℤ) : Fld β) * (gen β ^ (q.1.1 : ℕ) *
          calgXi β (Pi.single q.1.2 1)) := by
    intro q
    rw [calgXi_smul]
    unfold clowLad
    rw [clow_calgXi_rowA]
  simp_rw [hterm]
  constructor
  · push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ q : (Fin (J + 1) × Fin (dimP β)) × Fin r,
          |((((a q : ℕ) : ℝ) - ((b q : ℕ) : ℝ)) * (((gen β : Fld β) : ℝ) ^ (q.1.1 : ℕ) *
            ((calgXi β (Pi.single q.1.2 1) : Fld β) : ℝ)))|
        ≤ ∑ _q : (Fin (J + 1) × Fin (dimP β)) × Fin r, (D : ℝ) * β ^ J * Cξ := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [abs_mul, abs_mul, abs_pow]
          have hg : ((gen β : Fld β) : ℝ) = β := rfl
          rw [hg, abs_of_pos hβ0]
          have h1 : |((a q : ℕ) : ℝ) - ((b q : ℕ) : ℝ)| ≤ D := by
            have := clow_abs_sub_fin_le (a q) (b q); push_cast at this; exact this
          have h2 : β ^ (q.1.1 : ℕ) ≤ β ^ J :=
            pow_le_pow_right₀ hβ.le (Nat.lt_succ_iff.1 q.1.1.2)
          have h3 := hre q.1.2
          calc |((a q : ℕ) : ℝ) - ((b q : ℕ) : ℝ)| *
                (β ^ (q.1.1 : ℕ) * |((calgXi β (Pi.single q.1.2 1) : Fld β) : ℝ)|)
              ≤ D * (β ^ J * Cξ) := by gcongr
            _ = D * β ^ J * Cξ := by ring
      _ = r * ((J + 1) * dimP β) * D * Cξ * β ^ J := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  · intro σ hσ
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hρ : ‖σ (gen β)‖ ≤ 1 := (norm_emb_gen_lt_one hP σ hσ).le
    calc ∑ q : (Fin (J + 1) × Fin (dimP β)) × Fin r,
          ‖σ (((((a q : ℕ) : ℤ) - ((b q : ℕ) : ℤ) : ℤ) : Fld β) *
            (gen β ^ (q.1.1 : ℕ) * calgXi β (Pi.single q.1.2 1)))‖
        ≤ ∑ _q : (Fin (J + 1) × Fin (dimP β)) × Fin r, (D : ℝ) * Cξ := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [map_mul, map_mul, map_pow, map_intCast, norm_mul, norm_mul, norm_pow]
          have h1 : ‖(((((a q : ℕ) : ℤ) - ((b q : ℕ) : ℤ) : ℤ)) : ℂ)‖ ≤ D := by
            rw [Complex.norm_intCast]
            have := clow_abs_sub_fin_le (a q) (b q)
            exact_mod_cast this
          have h2 : ‖σ (gen β)‖ ^ (q.1.1 : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hρ
          have h3 := hst q.1.2 σ
          calc ‖(((((a q : ℕ) : ℤ) - ((b q : ℕ) : ℤ) : ℤ)) : ℂ)‖ *
                (‖σ (gen β)‖ ^ (q.1.1 : ℕ) * ‖σ (calgXi β (Pi.single q.1.2 1))‖)
              ≤ D * (1 * Cξ) := by gcongr
            _ = D * Cξ := by ring
      _ = r * ((J + 1) * dimP β) * D * Cξ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

/-- Paper, c:pisot-lower-elimination (proof): the coefficients of the ladder frequencies. -/
theorem clow_lad_norm_bound (hP : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D r J : ℕ) (a : (Fin (J + 1) × Fin (dimP β)) × Fin r → Fin D)
      (i : Fin (dimP β)), |(clowFreq (clowLad (β := β) J) a i : ℝ)| ≤
        r * ((J + 1) * dimP β) * D * C * β ^ J := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨C, hC, hCb⟩ := calgA_pow_entry_le hP
  refine ⟨C, hC, fun D r J a i => ?_⟩
  have hcard : (Fintype.card ((Fin (J + 1) × Fin (dimP β)) × Fin r) : ℝ) =
      r * ((J + 1) * dimP β) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  unfold clowFreq
  rw [Finset.sum_apply]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : (Fin (J + 1) × Fin (dimP β)) × Fin r,
        |(((((a q : ℕ) : ℤ) • clowLad J q.1) i : ℤ) : ℝ)|
      ≤ ∑ _q : (Fin (J + 1) × Fin (dimP β)) × Fin r, (D : ℝ) * (C * β ^ J) := by
        refine Finset.sum_le_sum fun q _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul]
        have h1 : |((a q : ℕ) : ℝ)| ≤ D := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (a q).2.le
        have h2 : |((clowLad J q.1 i : ℤ) : ℝ)| ≤ C * β ^ J := by
          unfold clowLad clowRowA
          simp only [vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          refine ((hCb q.1.1 q.1.2 i).1).trans ?_
          gcongr
          · exact hβ.le
          · exact Nat.lt_succ_iff.1 q.1.1.2
        gcongr
    _ = r * ((J + 1) * dimP β) * D * C * β ^ J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

end GelfondSarnak.PisotNumeration
