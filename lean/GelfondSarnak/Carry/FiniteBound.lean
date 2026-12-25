module

public import GelfondSarnak.Carry.Averaging
public import GelfondSarnak.Carry.Tree
public import GelfondSarnak.Carry.Parameters

@[expose] public section

/-!
# The complete finite-carry correlation bound

The upper, possibly incomplete block is retained by the exact tree
identity. All remaining estimates use only the complete low blocks.
-/

noncomputable section

namespace GelfondSarnak

open Classical
open scoped BigOperators

theorem canonicalCarryBlocks_eq_radixPrefix {s Q R : ℕ} (hR : 0 < R) (m : ℕ)
    (D : Fin s → Fin Q) :
    canonicalCarryBlocks hR m (fun j => (D j).val) =
      List.ofFn (fun h : Fin m => fun j => radixPrefix hR m (D j) h) := by
  apply congrArg List.ofFn
  funext h j
  apply Fin.ext
  exact (radixPrefix_apply_val hR m (D j) h).symm

/-- Paper: `b:lem-randomoffsets`, a larger residue modulus does not change complete low blocks. -/
theorem radixPrefix_residuePrefix {Q Q₀ R m : ℕ} (hR : 0 < R) (hQ₀ : 0 < Q₀)
    (hdiv : R ^ m ∣ Q₀) (n : Fin Q) :
    radixPrefix hR m (residuePrefix Q₀ hQ₀ n) = radixPrefix hR m n := by
  unfold radixPrefix
  apply congrArg (radixEquiv R m)
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ hdiv

theorem offsetMomentMajorant_nonneg {a s q Z H Q m : ℕ} (hR : 0 < Z * H)
    (j₀ : Fin s) (D : Fin s → Fin Q) (g : ℝ) :
    0 ≤ offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀ D g := by
  unfold offsetMomentMajorant
  positivity

/-- Paper: `b:lem-randomoffsets`, the majorant depends only on the original residue modulo `Q₀`. -/
theorem offsetMomentMajorant_residuePrefix {a s q Z H Q Q₀ m : ℕ}
    (hR : 0 < Z * H) (hQ₀ : 0 < Q₀) (hdiv : (Z * H) ^ m ∣ Q₀)
    (j₀ : Fin s) (D : Fin s → Fin Q) (g : ℝ) :
    offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀
      (fun j => residuePrefix Q₀ hQ₀ (D j)) g =
      offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀ D g := by
  unfold offsetMomentMajorant foreignFailureCount
  simp_rw [radixPrefix_residuePrefix hR hQ₀ hdiv]

/-- Paper: `b:lem-randomoffsets`, the exact continuation may use any equal radix expression. -/
theorem exists_finiteCarryContinuation_of_power {a s q Q M : ℕ}
    (hq : 2 ≤ q) (hM : 0 < M) (b m : ℕ) (hpower : M = q ^ b)
    (hQ : 0 < Q) (hdiv : M ^ m ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (D : Fin s → Fin Q) :
    ∃ F : CarryState a s → ℂ, (∀ r, ‖F r‖ ≤ 1) ∧
      ∀ r, finiteCarryCorrelation q w D r =
        carryIterate hM q w (canonicalCarryBlocks hM m (fun j => (D j).val)) F r := by
  subst M
  exact exists_finiteCarryContinuation hq b m hQ hdiv w hw D

/-- Paper: `b:lem-randomoffsets`, the full finite correlation is bounded by the original-offset
majorant. -/
theorem sqrt_finiteCarryCorrelation_le_majorant {a s q b h Q m : ℕ}
    (ha : 0 < a) (hq : 2 ≤ q) (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < q ^ h)
    (hQ : 0 < Q) (hdiv : (q ^ (b + h)) ^ m ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (D : Fin s → Fin Q) (hD₀ : (D j₀).val = 0) (r : CarryState a s) :
    let hR := Nat.mul_pos (isolation_cut_pos hZ) (pow_pos (by omega : 0 < q) h)
    let g := carryDefect q (w j₀) / (((q ^ b * q ^ h) ^ (a + 1) : ℕ) : ℝ)
    Real.sqrt ‖finiteCarryCorrelation q w D r‖ ≤
      offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀ D g := by
  dsimp only
  let hR : 0 < q ^ b * q ^ h :=
    Nat.mul_pos (isolation_cut_pos hZ) (pow_pos (by omega : 0 < q) h)
  have hdiv' : (q ^ b * q ^ h) ^ m ∣ Q := by simpa only [pow_add] using hdiv
  obtain ⟨F, hF, hEq⟩ := exists_finiteCarryContinuation_of_power (a := a) hq hR (b + h) m
    (pow_add q b h).symm hQ hdiv' w hw D
  rw [hEq r, canonicalCarryBlocks_eq_radixPrefix]
  have hzero (i : Fin m) : (radixPrefix hR m (D j₀) i).val = 0 := by
    rw [radixPrefix_apply_val, hD₀]
    simp
  exact sqrt_norm_carryIterate_le_average ha hq hZ hH w hw j₀
    (fun i j => radixPrefix hR m (D j) i) hzero F hF r

/-- Paper: `b:lem-randomoffsets`, the prescribed least-power parameters give the finite correlation
estimate. -/
theorem sqrt_finiteCarryCorrelation_le_paper_majorant {a s q Q m : ℕ}
    (ha : 0 < a) (hq : 2 ≤ q) (hQ : 0 < Q)
    (hdiv : (carryRadix a s q) ^ m ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (D : Fin s → Fin Q) (hD₀ : (D j₀).val = 0) (r : CarryState a s) :
    let hR := Nat.mul_pos (pow_pos (by omega : 0 < q) (carryLowerExponent a s q))
      (pow_pos (by omega : 0 < q) (carryUpperExponent s q))
    Real.sqrt ‖finiteCarryCorrelation q w D r‖ ≤
      offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀ D (carryRate a s q (w j₀)) := by
  have hs : 1 ≤ s := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j₀.isLt)
  have hsizes := paperCarrySizes_sufficient hs hq
    (carryLowerExponent_bound a s hq) (carryUpperExponent_bound s hq)
  have h := sqrt_finiteCarryCorrelation_le_majorant ha hq hsizes.1 hsizes.2 hQ hdiv w hw j₀ D hD₀ r
  simpa only [carryRate, carryRadix_eq_mul] using h

end GelfondSarnak
