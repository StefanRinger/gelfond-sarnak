module

public import GelfondSarnak.Carry.States
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# The explicit pair that isolates one carry defect

The two inputs have increments `a + 2` and base coordinates
`Z - a * (a + 2)` and `Z - a * (a + 2) + v * Z`.
Every incoming carry is allowed independently in the complete finite
array. Good foreign offsets contribute a change that is constant across
the cube and therefore disappears in its alternating sum.
-/

set_option autoImplicit false

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. The alternating real phase of a cube. -/
noncomputable def cubeSignedSum {a : ℕ} (f : CubeVertex a → ℝ) : ℝ :=
  ∑ ω, (-1 : ℝ) ^ ω.card * f ω

/-- Paper: b:lem-randomoffsets. The low base coordinate of the isolating pair. -/
def isolationBase (a Z : ℕ) : ℕ := Z - a * (a + 2)

/-- Paper: b:lem-randomoffsets. The total at a vertex of the explicit input. -/
def isolationTotal {a : ℕ} (Z v d r : ℕ) (ω : CubeVertex a) : ℕ :=
  isolationBase a Z + v * Z + ω.card * (a + 2) + d + r

/-- Paper: b:lem-randomoffsets. Clearance conditions for one foreign block. -/
structure GoodOffset (a q Z H d : ℕ) : Prop where
  low : (a + 2) ^ 2 ≤ d % Z
  high : d % Z + (a + 2) ^ 2 < Z
  top : d + q * Z < Z * H

/-- Paper: b:lem-randomoffsets. The cut is positive under the stated size condition. -/
theorem isolation_cut_pos {a Z : ℕ} (hZ : (a + 2) ^ 2 ≤ Z) : 0 < Z :=
  (Nat.pow_pos (by omega : 0 < a + 2)).trans_le hZ

/-- Paper: b:lem-randomoffsets. The low coordinate plus all increments reaches the cut. -/
theorem isolationBase_add {a Z : ℕ} (hZ : (a + 2) ^ 2 ≤ Z) :
    isolationBase a Z + a * (a + 2) = Z := by
  unfold isolationBase
  apply Nat.sub_add_cancel
  nlinarith

/-- Paper: b:lem-randomoffsets. The second input adds an exact multiple of the cut. -/
theorem isolationTotal_shift {a : ℕ} (Z v d r : ℕ) (ω : CubeVertex a) :
    isolationTotal Z v d r ω = isolationTotal Z 0 d r ω + v * Z := by
  unfold isolationTotal
  ring

/-- Paper: b:lem-randomoffsets. The reference offset carries exactly at the full vertex. -/
theorem isolation_reference_cut {a Z r : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hr : r ≤ a + 1) (ω : CubeVertex a) :
    isolationTotal Z 0 0 r ω / Z = if ω = Finset.univ then 1 else 0 := by
  have hpos := isolation_cut_pos hZ
  have hbase := isolationBase_add hZ
  have hcard := cubeVertex_card_le ω
  have hrZ : r < Z := by nlinarith
  by_cases hfull : ω = Finset.univ
  · have hc : ω.card = a := (cubeVertex_card_eq_iff ω).2 hfull
    rw [ite_eq_left hfull]
    have ht : isolationTotal Z 0 0 r ω = Z + r := by
      simp only [isolationTotal, zero_mul, add_zero, hc]
      omega
    rw [ht, Nat.add_div_left _ hpos, Nat.div_eq_of_lt hrZ]
  · rw [ite_eq_right hfull]
    have hc : ω.card < a := lt_of_le_of_ne hcard (by
      intro heq
      exact hfull ((cubeVertex_card_eq_iff ω).1 heq))
    have hm := Nat.mul_le_mul_right (a + 2) (Nat.succ_le_of_lt hc)
    apply Nat.div_eq_of_lt
    unfold isolationTotal
    nlinarith

/-- Paper: b:lem-randomoffsets. Every foreign vertex has the same upper part. -/
theorem isolation_foreign_cut {a q Z H d r : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hr : r ≤ a + 1) (hd : GoodOffset a q Z H d) (ω : CubeVertex a) :
    isolationTotal Z 0 d r ω / Z = d / Z + 1 := by
  have hpos := isolation_cut_pos hZ
  have hbase := isolationBase_add hZ
  have hc := cubeVertex_card_le ω
  have hmul := Nat.mul_le_mul_right (a + 2) hc
  let L := isolationBase a Z + ω.card * (a + 2) + d % Z + r
  have hL₀ : Z ≤ L := by
    dsimp [L]
    have := hd.low
    nlinarith
  have hL₁ : L < 2 * Z := by
    dsimp [L]
    have := hd.high
    nlinarith
  have hLdiv : L / Z = 1 := Nat.div_eq_of_lt_le (by simpa using hL₀) (by simpa using hL₁)
  have heq : isolationTotal Z 0 d r ω = L + Z * (d / Z) := by
    have := Nat.mod_add_div d Z
    dsimp [L, isolationTotal]
    nlinarith
  rw [heq, Nat.add_mul_div_left _ _ hpos, hLdiv]
  omega

/-- Paper: b:lem-randomoffsets. A good foreign block has enough room above the cut. -/
theorem goodOffset_upper_room {a q Z H d : ℕ} (hZ : 0 < Z)
    (hd : GoodOffset a q Z H d) : d / Z + q < H := by
  have h := (Nat.div_lt_iff_lt_mul hZ).2 (by simpa [Nat.mul_comm] using hd.top)
  simpa [Nat.add_mul_div_right _ _ hZ] using h

/-- Paper: b:lem-randomoffsets. The reference input has no outgoing carry. -/
theorem isolation_reference_lt {a q Z H v r : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hH : q < H) (hv : v < q) (hr : r ≤ a + 1) (ω : CubeVertex a) :
    isolationTotal Z v 0 r ω < Z * H := by
  have hpos := isolation_cut_pos hZ
  rw [Nat.mul_comm Z H]
  apply (Nat.div_lt_iff_lt_mul hpos).1
  rw [isolationTotal_shift, Nat.add_mul_div_right _ _ hpos,
    isolation_reference_cut hZ hr]
  split_ifs <;> omega

/-- Paper: b:lem-randomoffsets. Good foreign inputs have no outgoing carry. -/
theorem isolation_foreign_lt {a q Z H v d r : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hv : v < q) (hr : r ≤ a + 1) (hd : GoodOffset a q Z H d)
    (ω : CubeVertex a) : isolationTotal Z v d r ω < Z * H := by
  have hpos := isolation_cut_pos hZ
  have hroom := goodOffset_upper_room hpos hd
  rw [Nat.mul_comm Z H]
  apply (Nat.div_lt_iff_lt_mul hpos).1
  rw [isolationTotal_shift, Nat.add_mul_div_right _ _ hpos,
    isolation_foreign_cut hZ hr hd]
  omega

/-- Paper: b:lem-randomoffsets. The isolating base inputs lie inside their radix block. -/
theorem isolationBase_shift_lt {a q Z H v : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hH : q < H) (hv : v < q) : isolationBase a Z + v * Z < Z * H := by
  have h := isolation_reference_lt hZ hH hv (r := 0) (by omega)
    (∅ : CubeVertex a)
  simpa [isolationTotal] using h

/-- Paper: b:lem-randomoffsets. The two base inputs are distinct. -/
theorem isolationBase_shift_ne {a Z v : ℕ} (hZ : 0 < Z) (hv : 0 < v) :
    isolationBase a Z + v * Z ≠ isolationBase a Z := by
  have : 0 < v * Z := Nat.mul_pos hv hZ
  omega

/-- Paper: b:lem-randomoffsets. The signs on a nonempty cube sum to zero. -/
theorem cubeSign_sum {a : ℕ} (ha : 0 < a) :
    (∑ ω : CubeVertex a, (-1 : ℝ) ^ ω.card) = 0 := by
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, by simp⟩
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
  rw [Finset.powerset_univ] at h
  exact_mod_cast h

/-- Paper: b:lem-randomoffsets. Constant phase changes disappear on a nonempty cube. -/
theorem cubeSignedSum_const {a : ℕ} (ha : 0 < a) (c : ℝ) :
    cubeSignedSum (a := a) (fun _ => c) = 0 := by
  rw [cubeSignedSum, ← Finset.sum_mul, cubeSign_sum ha, zero_mul]

/-- Paper: b:lem-randomoffsets. The alternating sum preserves addition. -/
theorem cubeSignedSum_add {a : ℕ} (f g : CubeVertex a → ℝ) :
    cubeSignedSum (fun ω => f ω + g ω) = cubeSignedSum f + cubeSignedSum g := by
  simp [cubeSignedSum, mul_add, Finset.sum_add_distrib]

/-- Paper: b:lem-randomoffsets. The alternating sum preserves subtraction. -/
theorem cubeSignedSum_sub {a : ℕ} (f g : CubeVertex a → ℝ) :
    cubeSignedSum (fun ω => f ω - g ω) = cubeSignedSum f - cubeSignedSum g := by
  simp [cubeSignedSum, mul_sub, Finset.sum_sub_distrib]

/-- Paper: b:lem-randomoffsets. A contribution at the full vertex has sign `(-1)^a`. -/
theorem cubeSignedSum_full {a : ℕ} (c : ℝ) :
    cubeSignedSum (a := a) (fun ω => if ω = Finset.univ then c else 0) = (-1 : ℝ) ^ a * c := by
  simp [cubeSignedSum, mul_ite]

/-- Paper: b:lem-randomoffsets. Translation by a cut multiple changes only the upper weight. -/
theorem weightedDigitSum_add_cut {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (b n v : ℕ) :
    weightedDigitSum q w (n + v * q ^ b) - weightedDigitSum q w n =
      weightedDigitSum q w (n / q ^ b + v) - weightedDigitSum q w (n / q ^ b) := by
  have hpos : 0 < q ^ b := pow_pos (by omega) _
  have hlo := weightedDigitSum_add_pow_mul hq w hw b (n % q ^ b) (n / q ^ b)
    (Nat.mod_lt n hpos)
  rw [Nat.mod_add_div] at hlo
  have hhi := weightedDigitSum_add_pow_mul hq w hw b (n % q ^ b) (n / q ^ b + v)
    (Nat.mod_lt n hpos)
  have heq : n % q ^ b + q ^ b * (n / q ^ b + v) = n + v * q ^ b := by
    have := Nat.mod_add_div n (q ^ b)
    nlinarith
  rw [heq] at hhi
  linarith

/-- Paper: b:lem-randomoffsets. The reference pair isolates precisely one carry increment. -/
theorem isolation_reference_phase {a q b v : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hv : v < q) (w : ℕ → ℝ) (hw : w 0 = 0)
    (r : CubeVertex a → ℕ) (hr : ∀ ω, r ω ≤ a + 1) :
    cubeSignedSum (fun ω => weightedDigitSum q w (isolationTotal (q ^ b) v 0 (r ω) ω) -
      weightedDigitSum q w (isolationTotal (q ^ b) 0 0 (r ω) ω)) =
      (-1 : ℝ) ^ a * (weightedDigitSum q w (v + 1) - w v - w 1) := by
  have hone : weightedDigitSum q w 1 = w 1 := weightedDigitSum_of_lt w hw (by omega)
  have hsmall : weightedDigitSum q w v = w v := weightedDigitSum_of_lt w hw hv
  have hpoint (ω : CubeVertex a) :
      weightedDigitSum q w (isolationTotal (q ^ b) v 0 (r ω) ω) -
        weightedDigitSum q w (isolationTotal (q ^ b) 0 0 (r ω) ω) =
      w v + if ω = Finset.univ then weightedDigitSum q w (v + 1) - w v - w 1 else 0 := by
    rw [isolationTotal_shift, weightedDigitSum_add_cut hq w hw,
      isolation_reference_cut hZ (hr ω)]
    split_ifs <;> simp [hsmall, hone, add_comm] <;> ring
  simp_rw [hpoint]
  rw [cubeSignedSum_add, cubeSignedSum_const ha, cubeSignedSum_full, zero_add]

/-- Paper: b:lem-randomoffsets. Every good foreign offset cancels for arbitrary digit weights. -/
theorem isolation_foreign_phase {a q b H v d : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hd : GoodOffset a q (q ^ b) H d)
    (w : ℕ → ℝ) (hw : w 0 = 0) (r : CubeVertex a → ℕ)
    (hr : ∀ ω, r ω ≤ a + 1) :
    cubeSignedSum (fun ω => weightedDigitSum q w (isolationTotal (q ^ b) v d (r ω) ω) -
      weightedDigitSum q w (isolationTotal (q ^ b) 0 d (r ω) ω)) = 0 := by
  have hpoint (ω : CubeVertex a) :
      weightedDigitSum q w (isolationTotal (q ^ b) v d (r ω) ω) -
        weightedDigitSum q w (isolationTotal (q ^ b) 0 d (r ω) ω) =
      weightedDigitSum q w (d / q ^ b + 1 + v) - weightedDigitSum q w (d / q ^ b + 1) := by
    rw [isolationTotal_shift, weightedDigitSum_add_cut hq w hw,
      isolation_foreign_cut hZ (hr ω) hd]
  simp_rw [hpoint]
  exact cubeSignedSum_const ha _

end GelfondSarnak
