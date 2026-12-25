module

public import GelfondSarnak.Carry.Pair
public import GelfondSarnak.Foundation.PairContraction

@[expose] public section

/-!
# Norm contraction of one carry block

Two distinct inputs with identical outgoing state are combined before
the triangle inequality. This retains exactly the loss of their phase pair.
-/

noncomputable section

open scoped BigOperators

namespace GelfondSarnak

theorem circleNorm_neg_one_pow_mul (a : ℕ) (x : ℝ) :
    circleNorm ((-1 : ℝ) ^ a * x) = circleNorm x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    rw [show (-1 : ℝ) ^ a * -1 * x = -((-1 : ℝ) ^ a * x) by ring]
    rw [circleNorm_neg, ih]

theorem norm_phasePair_mul (x y : ℝ) (c : ℂ) :
    ‖e x * c + e y * c‖ = ‖1 + e (y - x)‖ * ‖c‖ := by
  have hey : e y = e x * e (y - x) := by
    rw [← e_add]
    congr 1
    ring
  rw [hey]
  calc
    ‖e x * c + e x * e (y - x) * c‖ = ‖e x * ((1 + e (y - x)) * c)‖ := by
      congr 1
      ring
    _ = ‖1 + e (y - x)‖ * ‖c‖ := by simp only [norm_mul, norm_e, one_mul]

/-- Paper: `b:lem-randomoffsets`, combining an isolated pair before taking norms. -/
theorem norm_sum_le_of_pair {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (a b : ι) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (B γ : ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hpair : ‖f a + f b‖ ≤ (2 - γ) * B) :
    ‖∑ i ∈ s, f i‖ ≤ ((s.card : ℝ) - γ) * B := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
  have hc : ((s.erase a).erase b).card + 2 = s.card := by
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := Finset.card_erase_add_one hb'
    omega
  have hcR : (((s.erase a).erase b).card : ℝ) + 2 = (s.card : ℝ) := by
    exact_mod_cast hc
  have hsplit : (∑ i ∈ s, f i) = (f a + f b) + ∑ i ∈ (s.erase a).erase b, f i := by
    rw [← Finset.sum_erase_add s f ha, ← Finset.sum_erase_add (s.erase a) f hb']
    abel
  rw [hsplit]
  calc
    ‖(f a + f b) + ∑ i ∈ (s.erase a).erase b, f i‖ ≤
        ‖f a + f b‖ + ‖∑ i ∈ (s.erase a).erase b, f i‖ := norm_add_le _ _
    _ ≤ (2 - γ) * B + ∑ i ∈ (s.erase a).erase b, ‖f i‖ :=
      add_le_add hpair (norm_sum_le _ _)
    _ ≤ (2 - γ) * B + ∑ _i ∈ (s.erase a).erase b, B := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i hi
      exact hf i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    _ = ((s.card : ℝ) - γ) * B := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← hcR]
      ring

/-- Paper: `b:lem-randomoffsets`, one finite phase-weighted transition average. -/
def finitePhaseAverage {ι κ : Type*} [Fintype ι] (phase : ι → ℝ) (next : ι → κ)
    (f : κ → ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i, e (phase i) * f (next i)

/-- Paper: `b:lem-randomoffsets`, every block has operator norm at most one. -/
theorem norm_finitePhaseAverage_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (phase : ι → ℝ) (next : ι → κ) (f : κ → ℂ) (B : ℝ)
    (hf : ∀ k, ‖f k‖ ≤ B) : ‖finitePhaseAverage phase next f‖ ≤ B := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ‖∑ i, e (phase i) * f (next i)‖ ≤ (Fintype.card ι : ℝ) * B := by
    calc
      ‖∑ i, e (phase i) * f (next i)‖ ≤ ∑ i, ‖e (phase i) * f (next i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, B := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [norm_mul, norm_e, one_mul] using hf (next i)
      _ = (Fintype.card ι : ℝ) * B := by simp
  have hnorm : ‖(Fintype.card ι : ℂ)⁻¹‖ = (Fintype.card ι : ℝ)⁻¹ := by simp
  rw [finitePhaseAverage, norm_mul, hnorm]
  calc
    (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, e (phase i) * f (next i)‖ ≤
        (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-- Paper: `b:lem-randomoffsets`, the exact normalized loss of one phase pair. -/
theorem norm_finitePhaseAverage_le_of_pair {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (phase : ι → ℝ) (next : ι → κ) (f : κ → ℂ) (a b : ι) (hab : a ≠ b)
    (hnext : next a = next b) (B γ : ℝ) (hB : 0 ≤ B)
    (hf : ∀ k, ‖f k‖ ≤ B) (hphase : ‖1 + e (phase b - phase a)‖ = 2 - γ) :
    ‖finitePhaseAverage phase next f‖ ≤
      (1 - γ / (Fintype.card ι : ℝ)) * B := by
  classical
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum := norm_sum_le_of_pair Finset.univ (fun i => e (phase i) * f (next i))
    a b (Finset.mem_univ _) (Finset.mem_univ _) hab B γ
    (fun i _ => by simpa only [norm_mul, norm_e, one_mul] using hf (next i))
    (show ‖e (phase a) * f (next a) + e (phase b) * f (next b)‖ ≤ (2 - γ) * B by
      rw [hnext, norm_phasePair_mul, hphase]
      exact mul_le_mul_of_nonneg_left (hf _) (hphase ▸ norm_nonneg _))
  have hnorm : ‖(Fintype.card ι : ℂ)⁻¹‖ = (Fintype.card ι : ℝ)⁻¹ := by simp
  rw [finitePhaseAverage, norm_mul, hnorm]
  calc
    (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, e (phase i) * f (next i)‖ ≤
        (Fintype.card ι : ℝ)⁻¹ * (((Fintype.card ι : ℝ) - γ) * B) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
    _ = (1 - γ / (Fintype.card ι : ℝ)) * B := by
      field_simp
      <;> ring

/-- Paper: `b:lem-randomoffsets`, the carry-block transfer operator. -/
def carryOperator {a s M : ℕ} (hM : 0 < M) (q : ℕ) (w : Fin s → ℕ → ℝ)
    (d : Fin s → Fin M) (f : CarryState a s → ℂ) (r : CarryState a s) : ℂ :=
  finitePhaseAverage (fun u => carryBlockPhase q w u d r) (fun u => carryStep hM u d r) f

/-- Paper: `b:lem-randomoffsets`, a carry block cannot increase the row bound. -/
theorem norm_carryOperator_le {a s M : ℕ} (hM : 0 < M) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (d : Fin s → Fin M) (f : CarryState a s → ℂ) (B : ℝ)
    (hf : ∀ r, ‖f r‖ ≤ B) (r : CarryState a s) :
    ‖carryOperator hM q w d f r‖ ≤ B := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact norm_finitePhaseAverage_le _ _ _ _ hf

/-- Paper: `b:lem-randomoffsets`, every good block loses the full carry defect. -/
theorem norm_carryOperator_good_le {a s q b H : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < H)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (d : Fin s → Fin (q ^ b * H)) (j₀ : Fin s) (hd₀ : (d j₀).val = 0)
    (hd : ∀ j, j ≠ j₀ → GoodOffset a q (q ^ b) H (d j).val)
    (f : CarryState a s → ℂ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ r, ‖f r‖ ≤ B)
    (r : CarryState a s) :
    ‖carryOperator (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w d f r‖ ≤
      (1 - carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ)) * B := by
  have hR : 0 < q ^ b * H := Nat.mul_pos (isolation_cut_pos hZ) (by omega)
  letI : Nonempty (Fin (q ^ b * H)) := ⟨⟨0, hR⟩⟩
  obtain ⟨v, hv₀, hv, hdefect⟩ := digitDefect_attained hq (w j₀)
  obtain ⟨u₀, u₁, hne, hnext, hphase⟩ :=
    exists_isolating_carryPair ha hq hZ hH hv₀ hv w hw d r j₀ hd₀ hd
  have hnorm : ‖1 + e (carryBlockPhase q w u₁ d r - carryBlockPhase q w u₀ d r)‖ =
      2 - carryDefect q (w j₀) := by
    rw [hphase, norm_one_add_e, circleNorm_neg_one_pow_mul, hdefect, carryDefect]
    ring
  simpa only [carryOperator, card_carryInput] using
    norm_finitePhaseAverage_le_of_pair (fun u => carryBlockPhase q w u d r)
      (fun u => carryStep hR u d r) f u₀ u₁ hne hnext B (carryDefect q (w j₀)) hB hf hnorm

end GelfondSarnak
