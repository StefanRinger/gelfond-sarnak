import GelfondSarnak.PisotNumeration.CSmp4Digits
import GelfondSarnak.PisotNumeration.CTorLift

/-!
# Grid readings of the upper words

Paper, proof of Proposition `c:arithmetic-sampling`: "The original upper words are replaced
by their grid readings before any translation", with Lemma `c:window-reading` (b).

* `csmp4GridIdx R y`: the residues `⌊R y_m⌋ mod R`; functions of it are grid functions of
  denominator `R` (`csmp4_gridFun`), and `π(y)` lies in its cell (`csmp4_mem_cell`);
* `csmp4_read_eq`: at an actual input `x ≥ 0` whose grid cell at the cut `B ≥ 2W` is good,
  the reading is the actual word `[B − 2W, B − W)`;
* `csmp4_card_bad_le`: the bad cells number at most `V R^d` when their union has Haar
  measure at most `V` (cells have measure `R^{-d}` and are disjoint).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Finset

/-! ### The grid index -/

/-- The grid index `(⌊R y_m⌋ mod R)_m` of a point `y ∈ ℝ^d`. -/
def csmp4GridIdx {d : ℕ} (R : ℕ) (hR : 0 < R) (y : Fin d → ℝ) : Fin d → Fin R := fun m =>
  ⟨(⌊(R : ℝ) * y m⌋ % (R : ℤ)).toNat, by
    have h1 := Int.emod_nonneg ⌊(R : ℝ) * y m⌋ (by exact_mod_cast hR.ne' : (R : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ⌊(R : ℝ) * y m⌋ (by exact_mod_cast hR : (0 : ℤ) < R)
    omega⟩

/-- Functions of the grid index are grid functions of denominator `R`. -/
theorem csmp4_gridFun {d : ℕ} (R : ℕ) (hR : 0 < R) {α : Type*} (F : (Fin d → Fin R) → α)
    (G : α → ℂ) : CUpGridFunction d R (fun y => G (F (csmp4GridIdx R hR y))) := by
  intro y y' h
  have : csmp4GridIdx R hR y = csmp4GridIdx R hR y' := by
    funext m
    apply Fin.ext
    simp only [csmp4GridIdx]
    rw [show ⌊(R : ℝ) * y m⌋ % (R : ℤ) = ⌊(R : ℝ) * y' m⌋ % (R : ℤ) from h m]
  simp only [this]

/-- `π(y)` lies in the cell of its grid index. -/
theorem csmp4_mem_cell {d : ℕ} (R : ℕ) (hR : 0 < R) (y : Fin d → ℝ) :
    ctorProj y ∈ ctorCell R (csmp4GridIdx R hR y) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨fun m => y m - ((⌊(R : ℝ) * y m⌋ / (R : ℤ) : ℤ) : ℝ), fun m => ?_, ?_⟩
  · set z := ⌊(R : ℝ) * y m⌋ with hz
    have hdiv := Int.mul_ediv_add_emod z (R : ℤ)
    have h1 := Int.emod_nonneg z (by exact_mod_cast hR.ne' : (R : ℤ) ≠ 0)
    have hfl1 : (z : ℝ) ≤ (R : ℝ) * y m := Int.floor_le _
    have hfl2 : (R : ℝ) * y m < z + 1 := Int.lt_floor_add_one _
    have hcast : (((z % (R : ℤ)).toNat : ℕ) : ℝ) = ((z % (R : ℤ) : ℤ) : ℝ) := by
      rw [show ((z % (R : ℤ)).toNat : ℝ) = (((z % (R : ℤ)).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg h1]
    have hzr : (z : ℝ) = (R : ℝ) * ((z / (R : ℤ) : ℤ) : ℝ) + ((z % (R : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv.symm
    simp only [csmp4GridIdx, ← hz]
    rw [hcast]
    constructor
    · rw [div_le_iff₀ hR0]; nlinarith
    · rw [lt_div_iff₀ hR0]; nlinarith
  · funext m
    simp only [ctorProj]
    rw [AddCircle.coe_sub]
    have : ((((⌊(R : ℝ) * y m⌋ / (R : ℤ) : ℤ) : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨⌊(R : ℝ) * y m⌋ / (R : ℤ), by simp⟩
    rw [this, sub_zero]

/-! ### Reading the actual words -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:window-reading (b) at an actual input. If the grid cell of
`p_B(x) = physPoint(−x/β^B)`, `B ≥ 2W`, is good, the reading of the cell is the actual word
`e_{B−W−1}(x) ⋯ e_{B−2W}(x)`. -/
theorem csmp4_read_eq (hcode : CTorCodeStatement β) {R W : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * W), κ.word.drop W = read g)
    {x : ℝ} (hx : 0 ≤ x) {B : ℕ} (hB : 2 * W ≤ B)
    (hg : csmp4GridIdx R hR (physPoint β (-(x / β ^ B))) ∉ bad) :
    read (csmp4GridIdx R hR (physPoint β (-(x / β ^ B)))) = clocWord β x (B - W) W := by
  obtain ⟨κ, hκ, -⟩ := hcode.1 x hx B (2 * W) hB
  have h := hread _ hg _ (csmp4_mem_cell R hR _) κ
  rw [← h, hκ]
  exact csmp4_clocWord_drop x B W

/-- The upper coordinate of a copy: `P · q_b(1) = q_b(P) = physPoint(−(P/c)/β^b)`. -/
theorem csmp4_upperV_mul (c : ℝ) (b : ℕ) (P : ℝ) :
    (fun m => P * csampPt β c b 1 m) = physPoint β (-((P / c) / β ^ b)) := by
  funext m
  simp only [csampPt, physPoint]
  ring

/-! ### Counting bad cells -/

/-- The open box inside a cell. -/
def csmp4OpenBox {d : ℕ} (R : ℕ) (g : Fin d → Fin R) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (((g i : ℕ) : ℝ) / R) ((((g i : ℕ) : ℝ) + 1) / R)

theorem csmp4_openBox_disjoint {d : ℕ} {R : ℕ} (hR : 0 < R) {g g' : Fin d → Fin R}
    (hne : g ≠ g') : Disjoint (csmp4OpenBox R g) (csmp4OpenBox R g') := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [Set.disjoint_left]
  intro y hy hy'
  apply hne
  funext i
  have h1 := hy i (Set.mem_univ i)
  have h2 := hy' i (Set.mem_univ i)
  simp only [Set.mem_Ioo] at h1 h2
  rw [div_lt_iff₀ hR0, lt_div_iff₀ hR0] at h1 h2
  apply Fin.ext
  have a1 : ((g i : ℕ) : ℝ) < ((g' i : ℕ) : ℝ) + 1 := by linarith [h1.1, h2.2]
  have a2 : ((g' i : ℕ) : ℝ) < ((g i : ℕ) : ℝ) + 1 := by linarith [h2.1, h1.2]
  have b1 : (g i : ℕ) < (g' i : ℕ) + 1 := by exact_mod_cast a1
  have b2 : (g' i : ℕ) < (g i : ℕ) + 1 := by exact_mod_cast a2
  omega

theorem csmp4_openBox_volume {d : ℕ} {R : ℕ} (hR : 0 < R) (g : Fin d → Fin R) :
    volume (csmp4OpenBox R g) = ENNReal.ofReal ((1 / (R : ℝ)) ^ d) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  unfold csmp4OpenBox
  rw [Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
    rw [← sub_div]; exact div_nonneg (by linarith) hR0.le)]
  congr 1
  rw [Finset.prod_congr rfl (fun i _ => show (((g i : ℕ) : ℝ) + 1) / R - ((g i : ℕ) : ℝ) / R =
    1 / R by ring), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Paper: c:window-reading (b), counted: if the union of the cells of a finite set `B` of
grid indices has Haar measure at most `V`, then `#B ≤ V R^d`. -/
theorem csmp4_card_bad_le {d R : ℕ} (hR : 0 < R) (B : Finset (Fin d → Fin R)) {V : ℝ}
    (hV0 : 0 ≤ V) (hvol : volume (⋃ g ∈ B, ctorCell R g) ≤ ENNReal.ofReal V) :
    (B.card : ℝ) ≤ V * (R : ℝ) ^ d := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set cube : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (0 + 1) with hcube
  have hmp := ctorTor_proj_measurePreserving (ι := Fin d) 0
  simp only [Pi.zero_apply] at hmp
  rw [← Measure.restrict_pi_pi] at hmp
  have hsub_cube : (⋃ g ∈ B, csmp4OpenBox R g) ⊆ cube := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨g, -, hy⟩ := hy
    intro i _
    have h1 := hy i (Set.mem_univ i)
    simp only [Set.mem_Ioo] at h1
    have hg : ((g i : ℕ) : ℝ) + 1 ≤ R := by exact_mod_cast (g i).2
    constructor
    · exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hR0.le) h1.1
    · rw [zero_add]
      exact h1.2.le.trans ((div_le_one hR0).2 hg)
  have hsub_pre : (⋃ g ∈ B, csmp4OpenBox R g) ⊆ ctorProj ⁻¹' (⋃ g ∈ B, ctorCell R g) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨g, hg, hy⟩ := hy
    simp only [Set.mem_preimage, Set.mem_iUnion]
    refine ⟨g, hg, y, fun i => ?_, rfl⟩
    have h1 := hy i (Set.mem_univ i)
    exact ⟨h1.1.le, h1.2⟩
  have hmeas : ∀ g ∈ B, MeasurableSet (csmp4OpenBox R g) := fun g _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hdisj : (B : Set (Fin d → Fin R)).PairwiseDisjoint (csmp4OpenBox R) :=
    fun g _ g' _ hne => csmp4_openBox_disjoint hR hne
  have hsum : volume (⋃ g ∈ B, csmp4OpenBox R g) = B.card * ENNReal.ofReal ((1 / (R : ℝ)) ^ d) := by
    rw [measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl fun g _ =>
      csmp4_openBox_volume hR g, Finset.sum_const, nsmul_eq_mul]
  have hle : volume (⋃ g ∈ B, csmp4OpenBox R g) ≤ volume (⋃ g ∈ B, ctorCell R g) := by
    calc volume (⋃ g ∈ B, csmp4OpenBox R g)
        = (Measure.pi fun _ => (volume : Measure ℝ)) ((⋃ g ∈ B, csmp4OpenBox R g) ∩ cube) := by
          rw [Set.inter_eq_left.mpr hsub_cube]; rfl
      _ = ((Measure.pi fun _ => (volume : Measure ℝ)).restrict cube)
            (⋃ g ∈ B, csmp4OpenBox R g) :=
          (Measure.restrict_apply (MeasurableSet.biUnion B.countable_toSet hmeas)).symm
      _ ≤ ((Measure.pi fun _ => (volume : Measure ℝ)).restrict cube)
            (ctorProj ⁻¹' (⋃ g ∈ B, ctorCell R g)) := measure_mono hsub_pre
      _ ≤ volume (⋃ g ∈ B, ctorCell R g) := ctorTor_mp_preimage_le hmp _
  have htot := (hsum ▸ hle).trans hvol
  have hpow : (0 : ℝ) ≤ (1 / (R : ℝ)) ^ d := by positivity
  rw [show ((B.card : ENNReal)) = ENNReal.ofReal (B.card : ℝ) by simp,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff hV0] at htot
  have hRd : (0 : ℝ) < (R : ℝ) ^ d := by positivity
  have : (1 / (R : ℝ)) ^ d * (R : ℝ) ^ d = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hR0.ne', one_pow]
  nlinarith

end GelfondSarnak.PisotNumeration
