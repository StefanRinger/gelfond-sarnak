module

public import GelfondSarnak.Carry.Contraction

@[expose] public section

/-!
# Iterating the carry contraction

The continuation is arbitrary subject to a pointwise norm bound. A good
block contracts, and every remaining block is norm nonincreasing.
-/

noncomputable section

namespace GelfondSarnak

open Classical

/-- Paper: `b:lem-randomoffsets`, a block is good for every foreign offset. -/
def GoodCarryBlock {a s q Z H : ℕ} (j₀ : Fin s) (d : Fin s → Fin (Z * H)) : Prop :=
  ∀ j, j ≠ j₀ → GoodOffset a q Z H (d j).val

/-- Paper: `b:lem-randomoffsets`, the number of good blocks. -/
def goodCarryBlockCount {a s q Z H : ℕ} (j₀ : Fin s)
    (ds : List (Fin s → Fin (Z * H))) : ℕ := by
  classical
  exact (ds.filter fun d => GoodCarryBlock (a := a) (q := q) j₀ d).length

@[simp] theorem goodCarryBlockCount_nil {a s q Z H : ℕ} (j₀ : Fin s) :
    goodCarryBlockCount (a := a) (q := q) (Z := Z) (H := H) j₀ [] = 0 := by
  simp [goodCarryBlockCount]

theorem goodCarryBlockCount_cons {a s q Z H : ℕ} (j₀ : Fin s)
    (d : Fin s → Fin (Z * H)) (ds : List (Fin s → Fin (Z * H))) :
    goodCarryBlockCount (a := a) (q := q) j₀ (d :: ds) =
      (if GoodCarryBlock (a := a) (q := q) j₀ d then 1 else 0) +
        goodCarryBlockCount (a := a) (q := q) j₀ ds := by
  classical
  by_cases hd : GoodCarryBlock (a := a) (q := q) j₀ d <;>
    simp [goodCarryBlockCount, hd, Nat.add_comm]

/-- Paper: `b:lem-randomoffsets`, low-to-high block composition. -/
def carryIterate {a s M : ℕ} (hM : 0 < M) (q : ℕ) (w : Fin s → ℕ → ℝ) :
    List (Fin s → Fin M) → (CarryState a s → ℂ) → CarryState a s → ℂ
  | [], f => f
  | d :: ds, f => carryOperator hM q w d (carryIterate hM q w ds f)

theorem carry_block_factor_nonneg {a q b H : ℕ} (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < H) (w : ℕ → ℝ) :
    0 ≤ 1 - carryDefect q w / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ) := by
  have hZpos := isolation_cut_pos hZ
  have hR₂ : 2 ≤ q ^ b * H := by nlinarith
  have hpow : 2 ≤ (q ^ b * H) ^ (a + 1) :=
    hR₂.trans (Nat.le_pow (by omega : 0 < a + 1))
  have hN : 0 < (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (q ^ b * H) ^ (a + 1))
  have hΓ : carryDefect q w ≤ (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ) :=
    (carryDefect_le_two q w).trans (by exact_mod_cast hpow)
  have hratio := (div_le_one hN).2 hΓ
  linarith

/-- Paper: `b:lem-randomoffsets`, one factor is retained for every good block. -/
theorem norm_carryIterate_le {a s q b H : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < H)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (ds : List (Fin s → Fin (q ^ b * H))) (hd₀ : ∀ d ∈ ds, (d j₀).val = 0)
    (f : CarryState a s → ℂ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ r, ‖f r‖ ≤ B)
    (r : CarryState a s) :
    ‖carryIterate (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w ds f r‖ ≤
      (1 - carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ)) ^
        goodCarryBlockCount (a := a) (q := q) j₀ ds * B := by
  classical
  let ρ := 1 - carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ)
  have hρ : 0 ≤ ρ := carry_block_factor_nonneg hq hZ hH (w j₀)
  change ‖carryIterate _ q w ds f r‖ ≤ ρ ^ goodCarryBlockCount (a := a) (q := q) j₀ ds * B
  induction ds generalizing r with
  | nil => simpa [carryIterate] using hf r
  | cons d ds ih =>
    have hdhead : (d j₀).val = 0 := hd₀ d (by simp)
    have hdtail : ∀ d ∈ ds, (d j₀).val = 0 := fun d hd => hd₀ d (by simp [hd])
    have hbound : ∀ r, ‖carryIterate (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w ds f r‖ ≤
        ρ ^ goodCarryBlockCount (a := a) (q := q) j₀ ds * B := ih hdtail
    have hbound₀ : 0 ≤ ρ ^ goodCarryBlockCount (a := a) (q := q) j₀ ds * B :=
      mul_nonneg (pow_nonneg hρ _) hB
    by_cases hd : GoodCarryBlock (a := a) (q := q) j₀ d
    · have hstep := norm_carryOperator_good_le ha hq hZ hH w hw d j₀ hdhead hd
        (carryIterate (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w ds f)
        _ hbound₀ hbound r
      simpa only [carryIterate, goodCarryBlockCount_cons, hd, ite_true, ρ,
        pow_add, pow_one, mul_assoc] using hstep
    · have hstep := norm_carryOperator_le
        (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w d
        (carryIterate (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w ds f)
        _ hbound r
      simpa only [carryIterate, goodCarryBlockCount_cons, hd, ite_false, zero_add] using hstep

theorem one_sub_pow_le_exp_neg_mul (g : ℝ) (hg : g ≤ 1) (n : ℕ) :
    (1 - g) ^ n ≤ Real.exp (-g * (n : ℝ)) := by
  have hbase : 1 - g ≤ Real.exp (-g) := by linarith [Real.add_one_le_exp (-g)]
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - g) hbase n
  rw [← Real.exp_nat_mul] at hpow
  convert hpow using 1
  congr 1
  ring

/-- Paper: `b:lem-randomoffsets`, an exponential form of the iterated row contraction. -/
theorem norm_carryIterate_le_exp {a s q b H : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < H)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (ds : List (Fin s → Fin (q ^ b * H))) (hd₀ : ∀ d ∈ ds, (d j₀).val = 0)
    (f : CarryState a s → ℂ) (hf : ∀ r, ‖f r‖ ≤ 1) (r : CarryState a s) :
    ‖carryIterate (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w ds f r‖ ≤
      Real.exp (-(carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ)) *
        goodCarryBlockCount (a := a) (q := q) j₀ ds) := by
  have hiter := norm_carryIterate_le ha hq hZ hH w hw j₀ ds hd₀ f 1 (by norm_num) hf r
  have hratio : carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ) ≤ 1 := by
    have hfactor := carry_block_factor_nonneg hq hZ hH (w j₀)
    linarith
  calc
    _ ≤ (1 - carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ)) ^
        goodCarryBlockCount (a := a) (q := q) j₀ ds := by
      simpa only [mul_one] using hiter
    _ ≤ _ := one_sub_pow_le_exp_neg_mul _ hratio _

end GelfondSarnak
