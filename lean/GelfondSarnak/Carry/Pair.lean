module

public import GelfondSarnak.Carry.Isolation
public import GelfondSarnak.Foundation.Defect

@[expose] public section

/-!
# A pair of block inputs with identical continuation

This module packages the arithmetic isolation lemma into the finite
state interface used by the contraction argument. The phase difference
is the original digit-weight defect, including the endpoint `v = q - 1`.
-/

set_option autoImplicit false

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. The real phase emitted by one complete block. -/
noncomputable def carryBlockPhase {a s M : ℕ} (q : ℕ) (w : Fin s → ℕ → ℝ)
    (u : CarryInput a M) (d : Fin s → Fin M) (r : CarryState a s) : ℝ :=
  ∑ j, cubeSignedSum fun ω =>
    weightedDigitSum q (w j) (carryRemainder M u.1.val (fun i => (u.2 i).val)
      (d j).val (r j ω).val ω)

/-- Paper: b:lem-randomoffsets. There are exactly `M^(a+1)` independent block inputs. -/
theorem card_carryInput (a M : ℕ) : Fintype.card (CarryInput a M) = M ^ (a + 1) := by
  simp [CarryInput, Fintype.card_prod, Fintype.card_fun, pow_succ, Nat.mul_comm]

/-- Paper: b:lem-randomoffsets. The common increment is a valid block digit. -/
theorem isolation_increment_lt {a q Z H : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hH : q < H) : a + 2 < Z * H := by
  have hP : a + 2 < (a + 2) ^ 2 := by
    simpa [pow_two] using (Nat.lt_mul_self_iff.2 (by omega : 1 < a + 2))
  have hmul : Z ≤ Z * H := by
    simpa using Nat.mul_le_mul_left Z (show 1 ≤ H by omega)
  exact (hP.trans_le hZ).trans_le hmul

/-- Paper: b:lem-randomoffsets. One member of the explicit isolating pair. -/
def isolationInput {a q Z H : ℕ} (hZ : (a + 2) ^ 2 ≤ Z) (hH : q < H)
    (v : ℕ) (hv : v < q) : CarryInput a (Z * H) :=
  (⟨isolationBase a Z + v * Z, isolationBase_shift_lt hZ hH hv⟩,
    fun _ => ⟨a + 2, isolation_increment_lt hZ hH⟩)

/-- Paper: b:lem-randomoffsets. The packaged input has the arithmetic total already computed. -/
theorem isolationInput_total {a q Z H : ℕ} (hZ : (a + 2) ^ 2 ≤ Z) (hH : q < H)
    (v : ℕ) (hv : v < q) (d r : ℕ) (ω : CubeVertex a) :
    carryTotal (isolationInput hZ hH v hv).1.val
      (fun i => ((isolationInput hZ hH v hv).2 i).val) d r ω =
      isolationTotal Z v d r ω := by
  simp [isolationInput, carryTotal, isolationTotal]

/-- Paper: b:lem-randomoffsets. The two packaged inputs are distinct. -/
theorem isolationInput_ne {a q Z H v : ℕ} (hZ : (a + 2) ^ 2 ≤ Z) (hH : q < H)
    (hv₀ : 0 < v) (hv : v < q) :
    isolationInput hZ hH v hv ≠ isolationInput hZ hH 0 (by omega) := by
  intro h
  have hval := congrArg (fun u : CarryInput a (Z * H) => u.1.val) h
  change isolationBase a Z + v * Z = isolationBase a Z + 0 * Z at hval
  exact isolationBase_shift_ne (a := a) (isolation_cut_pos hZ) hv₀ (by simpa using hval)

/-- Paper: b:lem-randomoffsets. Every offset of either input fits inside the block. -/
theorem isolation_all_lt {a s q Z H v : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hH : q < H) (hv : v < q) (d : Fin s → Fin (Z * H)) (r : CarryState a s)
    (j₀ : Fin s) (hd₀ : (d j₀).val = 0)
    (hd : ∀ j, j ≠ j₀ → GoodOffset a q Z H (d j).val)
    (j : Fin s) (ω : CubeVertex a) :
    isolationTotal Z v (d j).val (r j ω).val ω < Z * H := by
  have hr : (r j ω).val ≤ a + 1 := Nat.le_of_lt_succ (r j ω).isLt
  by_cases hj : j = j₀
  · subst j
    rw [hd₀]
    exact isolation_reference_lt hZ hH hv hr ω
  · exact isolation_foreign_lt hZ hv hr (hd j hj) ω

/-- Paper: b:lem-randomoffsets. All outgoing carries of an isolating input are zero. -/
theorem carryStep_isolation_eq_zero {a s q Z H v : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hH : q < H) (hv : v < q) (d : Fin s → Fin (Z * H)) (r : CarryState a s)
    (j₀ : Fin s) (hd₀ : (d j₀).val = 0)
    (hd : ∀ j, j ≠ j₀ → GoodOffset a q Z H (d j).val) :
    carryStep (Nat.mul_pos (isolation_cut_pos hZ) (by omega))
      (isolationInput hZ hH v hv) d r = fun _ _ => ⟨0, by omega⟩ := by
  funext j ω
  apply Fin.ext
  change carryQuotient (Z * H) (isolationInput hZ hH v hv).1.val
    (fun i => ((isolationInput hZ hH v hv).2 i).val) (d j).val (r j ω).val ω = 0
  rw [carryQuotient, isolationInput_total]
  exact Nat.div_eq_of_lt (isolation_all_lt hZ hH hv d r j₀ hd₀ hd j ω)

/-- Paper: b:lem-randomoffsets. Modulo the radix, the explicit inputs retain their full totals. -/
theorem carryBlockPhase_isolation {a s q Z H v : ℕ} (hZ : (a + 2) ^ 2 ≤ Z)
    (hH : q < H) (hv : v < q) (w : Fin s → ℕ → ℝ)
    (d : Fin s → Fin (Z * H)) (r : CarryState a s) (j₀ : Fin s)
    (hd₀ : (d j₀).val = 0) (hd : ∀ j, j ≠ j₀ → GoodOffset a q Z H (d j).val) :
    carryBlockPhase q w (isolationInput hZ hH v hv) d r =
      ∑ j, cubeSignedSum fun ω => weightedDigitSum q (w j)
        (isolationTotal Z v (d j).val (r j ω).val ω) := by
  unfold carryBlockPhase
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg cubeSignedSum
  funext ω
  rw [carryRemainder, isolationInput_total,
    Nat.mod_eq_of_lt (isolation_all_lt hZ hH hv d r j₀ hd₀ hd j ω)]

/-- Paper: b:lem-randomoffsets. The full phase difference is the selected defect increment. -/
theorem isolationPair_phase {a s q b H v : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < H) (hv : v < q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (d : Fin s → Fin (q ^ b * H)) (r : CarryState a s) (j₀ : Fin s)
    (hd₀ : (d j₀).val = 0) (hd : ∀ j, j ≠ j₀ → GoodOffset a q (q ^ b) H (d j).val) :
    carryBlockPhase q w (isolationInput hZ hH v hv) d r -
      carryBlockPhase q w (isolationInput hZ hH 0 (by omega)) d r =
      (-1 : ℝ) ^ a * defectIncrement q (w j₀) v := by
  rw [carryBlockPhase_isolation hZ hH hv w d r j₀ hd₀ hd,
    carryBlockPhase_isolation hZ hH (show 0 < q by omega) w d r j₀ hd₀ hd,
    ← Finset.sum_sub_distrib]
  have hterm (j : Fin s) :
      cubeSignedSum (fun ω => weightedDigitSum q (w j)
        (isolationTotal (q ^ b) v (d j).val (r j ω).val ω)) -
      cubeSignedSum (fun ω => weightedDigitSum q (w j)
        (isolationTotal (q ^ b) 0 (d j).val (r j ω).val ω)) =
      if j = j₀ then (-1 : ℝ) ^ a * defectIncrement q (w j₀) v else 0 := by
    rw [← cubeSignedSum_sub]
    by_cases hj : j = j₀
    · subst j
      rw [ite_eq_left rfl]
      simp_rw [hd₀]
      rw [isolation_reference_phase ha hq hZ hv (w j₀) (hw j₀)
        (fun ω => (r j₀ ω).val) (fun ω => Nat.le_of_lt_succ (r j₀ ω).isLt),
        weightedDigitSum_eq_extendedWeight hq (w j₀) (hw j₀) (by omega)]
      rfl
    · rw [ite_eq_right hj]
      exact isolation_foreign_phase ha hq hZ (hd j hj) (w j) (hw j)
        (fun ω => (r j ω).val) (fun ω => Nat.le_of_lt_succ (r j ω).isLt)
  simp_rw [hterm]
  simp

/-- Paper: b:lem-randomoffsets. The explicit two inputs share all continuation data. -/
theorem exists_isolating_carryPair {a s q b H v : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < H) (hv₀ : 1 ≤ v) (hv : v < q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (d : Fin s → Fin (q ^ b * H)) (r : CarryState a s) (j₀ : Fin s)
    (hd₀ : (d j₀).val = 0) (hd : ∀ j, j ≠ j₀ → GoodOffset a q (q ^ b) H (d j).val) :
    ∃ u₀ u₁ : CarryInput a (q ^ b * H), u₀ ≠ u₁ ∧
      carryStep (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) u₀ d r =
        carryStep (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) u₁ d r ∧
      carryBlockPhase q w u₁ d r - carryBlockPhase q w u₀ d r =
        (-1 : ℝ) ^ a * defectIncrement q (w j₀) v := by
  refine ⟨isolationInput hZ hH 0 (by omega), isolationInput hZ hH v hv, ?_, ?_, ?_⟩
  · exact Ne.symm (isolationInput_ne hZ hH (by omega) hv)
  · rw [carryStep_isolation_eq_zero hZ hH (show 0 < q by omega) d r j₀ hd₀ hd,
      carryStep_isolation_eq_zero hZ hH hv d r j₀ hd₀ hd]
  · exact isolationPair_phase ha hq hZ hH hv w hw d r j₀ hd₀ hd

end GelfondSarnak
