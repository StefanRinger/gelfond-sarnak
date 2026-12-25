module

public import GelfondSarnak.Carry.Iteration
public import GelfondSarnak.Carry.Readout
public import GelfondSarnak.Carry.Radix

@[expose] public section

/-!
# Exact radix trees for the carry operator

The transition operator is the finite digit-window correlation itself.
Splitting an input into a low radix block and an arbitrary upper block
preserves both its phase and its final carry state.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. Low-to-high splitting of a finite integer. -/
def finLowHighEquiv (M T : ℕ) (hM : 0 < M) : Fin (M * T) ≃ Fin M × Fin T where
  toFun n := (⟨n.val % M, Nat.mod_lt _ hM⟩,
    ⟨n.val / M, (Nat.div_lt_iff_lt_mul hM).2 (by simpa [Nat.mul_comm] using n.isLt)⟩)
  invFun p := ⟨p.1.val + M * p.2.val, by
    have hl := p.1.isLt
    have hh := p.2.isLt
    nlinarith⟩
  left_inv n := Fin.ext (Nat.mod_add_div n.val M)
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext
    · simp [Nat.add_mod, Nat.mod_eq_of_lt p.1.isLt]
    · change (p.1.val + M * p.2.val) / M = p.2.val
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt p.1.isLt, Nat.zero_add]

/-- Paper: b:lem-randomoffsets. Joining one low and one high input. -/
def joinCarryInput {a M T : ℕ} (hM : 0 < M)
    (u : CarryInput a M) (v : CarryInput a T) : CarryInput a (M * T) :=
  ((finLowHighEquiv M T hM).symm (u.1, v.1),
    fun i => (finLowHighEquiv M T hM).symm (u.2 i, v.2 i))

/-- Paper: b:lem-randomoffsets. Joining offsets uses the same radix split. -/
def joinCarryOffsets {s M T : ℕ} (hM : 0 < M)
    (d : Fin s → Fin M) (D : Fin s → Fin T) : Fin s → Fin (M * T) :=
  fun j => (finLowHighEquiv M T hM).symm (d j, D j)

/-- Paper: b:lem-randomoffsets. All cube inputs split independently. -/
def carryInputLowHighEquiv (a M T : ℕ) (hM : 0 < M) :
    CarryInput a (M * T) ≃ CarryInput a M × CarryInput a T where
  toFun u := (((finLowHighEquiv M T hM u.1).1,
      fun i => (finLowHighEquiv M T hM (u.2 i)).1),
    ((finLowHighEquiv M T hM u.1).2,
      fun i => (finLowHighEquiv M T hM (u.2 i)).2))
  invFun uv := joinCarryInput hM uv.1 uv.2
  left_inv u := by
    apply Prod.ext
    · exact (finLowHighEquiv M T hM).symm_apply_apply u.1
    · funext i
      exact (finLowHighEquiv M T hM).symm_apply_apply (u.2 i)
  right_inv uv := by
    rcases uv with ⟨u,v⟩
    apply Prod.ext
    · apply Prod.ext
      · change ((finLowHighEquiv M T hM) ((finLowHighEquiv M T hM).symm (u.1, v.1))).1 = u.1
        exact congrArg Prod.fst ((finLowHighEquiv M T hM).apply_symm_apply (u.1, v.1))
      · funext i
        change ((finLowHighEquiv M T hM) ((finLowHighEquiv M T hM).symm (u.2 i, v.2 i))).1 = u.2 i
        exact congrArg Prod.fst ((finLowHighEquiv M T hM).apply_symm_apply (u.2 i, v.2 i))
    · apply Prod.ext
      · change ((finLowHighEquiv M T hM) ((finLowHighEquiv M T hM).symm (u.1, v.1))).2 = v.1
        exact congrArg Prod.snd ((finLowHighEquiv M T hM).apply_symm_apply (u.1, v.1))
      · funext i
        change ((finLowHighEquiv M T hM) ((finLowHighEquiv M T hM).symm (u.2 i, v.2 i))).2 = v.2 i
        exact congrArg Prod.snd ((finLowHighEquiv M T hM).apply_symm_apply (u.2 i, v.2 i))

/-- Paper: b:lem-randomoffsets. The full integer equals its emitted low block and upper carry input.
-/
theorem carryTotal_join {a s M T : ℕ} (hM : 0 < M)
    (u : CarryInput a M) (v : CarryInput a T)
    (d : Fin s → Fin M) (D : Fin s → Fin T) (r : CarryState a s)
    (j : Fin s) (ω : CubeVertex a) :
    carryTotal (joinCarryInput hM u v).1.val
      (fun i => ((joinCarryInput hM u v).2 i).val)
      (joinCarryOffsets hM d D j).val (r j ω).val ω =
    carryRemainder M u.1.val (fun i => (u.2 i).val) (d j).val (r j ω).val ω +
      M * carryTotal v.1.val (fun i => (v.2 i).val) (D j).val
        (carryStep hM u d r j ω).val ω := by
  have hlow := carryRemainder_add_mul_carryQuotient M u.1.val
    (fun i => (u.2 i).val) (d j).val (r j ω).val ω
  change carryTotal (u.1.val + M * v.1.val)
      (fun i => (u.2 i).val + M * (v.2 i).val)
      ((d j).val + M * (D j).val) (r j ω).val ω = _
  simp only [carryStep_val, carryTotal, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  nlinarith

/-- Paper: b:lem-randomoffsets. Final carry states agree under block composition. -/
theorem carryStep_join {a s M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    (u : CarryInput a M) (v : CarryInput a T)
    (d : Fin s → Fin M) (D : Fin s → Fin T) (r : CarryState a s) :
    carryStep (Nat.mul_pos hM hT) (joinCarryInput hM u v) (joinCarryOffsets hM d D) r =
      carryStep hT v D (carryStep hM u d r) := by
  funext j ω
  apply Fin.ext
  simp only [carryStep_val, carryQuotient]
  rw [carryTotal_join, ← Nat.div_div_eq_div_mul]
  have hl := carryRemainder_lt hM u.1.val (fun i => (u.2 i).val) (d j).val (r j ω).val ω
  rw [Nat.add_mul_div_left _ _ hM]
  simp [Nat.div_eq_of_lt hl, carryQuotient]

/-- Paper: b:lem-randomoffsets. Digit weights split exactly through a truncated upper block. -/
theorem weightedDigitSum_mod_add_mul {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (b T l n : ℕ) (hl : l < q ^ b) :
    weightedDigitSum q w ((l + q ^ b * n) % (q ^ b * T)) =
      weightedDigitSum q w l + weightedDigitSum q w (n % T) := by
  have hp : 0 < q ^ b := pow_pos (by omega) _
  have hmod : (l + q ^ b * n) % (q ^ b * T) = l + q ^ b * (n % T) := by
    rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add]

  rw [hmod]
  exact weightedDigitSum_add_pow_mul hq w hw b l (n % T) hl

/-- Paper: b:lem-randomoffsets. Full phases are sums of low and upper phases. -/
theorem carryBlockPhase_join {a s q T : ℕ} (hq : 2 ≤ q) (b : ℕ)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (u : CarryInput a (q ^ b)) (v : CarryInput a T)
    (d : Fin s → Fin (q ^ b)) (D : Fin s → Fin T) (r : CarryState a s) :
    carryBlockPhase q w (joinCarryInput (pow_pos (by omega : 0 < q) b) u v)
      (joinCarryOffsets (pow_pos (by omega : 0 < q) b) d D) r =
      carryBlockPhase q w u d r +
        carryBlockPhase q w v D (carryStep (pow_pos (by omega : 0 < q) b) u d r) := by
  unfold carryBlockPhase
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← cubeSignedSum_add]
  apply congrArg cubeSignedSum
  funext ω
  unfold carryRemainder
  rw [carryTotal_join]
  exact weightedDigitSum_mod_add_mul hq (w j) (hw j) b T _ _
    (carryRemainder_lt (pow_pos (by omega : 0 < q) b) _ _ _ _ _)

/-- Paper: b:lem-randomoffsets. The full finite average is exactly two successive block operators.
-/
theorem carryOperator_join {a s q T : ℕ} (hq : 2 ≤ q) (b : ℕ) (hT : 0 < T)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (d : Fin s → Fin (q ^ b)) (D : Fin s → Fin T)
    (f : CarryState a s → ℂ) (r : CarryState a s) :
    carryOperator (Nat.mul_pos (pow_pos (by omega : 0 < q) b) hT) q w
      (joinCarryOffsets (pow_pos (by omega : 0 < q) b) d D) f r =
      carryOperator (pow_pos (by omega : 0 < q) b) q w d
        (carryOperator hT q w D f) r := by
  classical
  unfold carryOperator finitePhaseAverage
  rw [← (carryInputLowHighEquiv a (q ^ b) T (pow_pos (by omega : 0 < q) b)).symm.sum_comp
    (fun u => e (carryBlockPhase q w u (joinCarryOffsets (pow_pos (by omega : 0 < q) b) d D) r) *
      f (carryStep (Nat.mul_pos (pow_pos (by omega : 0 < q) b) hT) u
        (joinCarryOffsets (pow_pos (by omega : 0 < q) b) d D) r))]
  rw [Fintype.sum_prod_type]
  change _ * (∑ u : CarryInput a (q ^ b), ∑ v : CarryInput a T,
      e (carryBlockPhase q w (joinCarryInput _ u v) (joinCarryOffsets _ d D) r) *
        f (carryStep _ (joinCarryInput _ u v) (joinCarryOffsets _ d D) r)) = _
  simp_rw [carryBlockPhase_join hq b w hw]
  simp_rw [e_add]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [carryStep_join (pow_pos (by omega : 0 < q) b) hT u v d D r]
  ring

/-- Paper: b:lem-randomoffsets. The modulus of `m` full radix blocks with an upper block. -/
def carryTreeModulus (M T : ℕ) : ℕ → ℕ
  | 0 => T
  | m + 1 => M * carryTreeModulus M T m

/-- Paper: b:lem-randomoffsets. The recursive modulus is the product of all radix block sizes. -/
theorem carryTreeModulus_eq (M T m : ℕ) : carryTreeModulus M T m = M ^ m * T := by
  induction m with
  | zero => simp [carryTreeModulus]
  | succ m ih => rw [carryTreeModulus, ih, pow_succ']; ac_rfl

/-- Paper: b:lem-randomoffsets. Every radix-tree modulus is positive. -/
theorem carryTreeModulus_pos {M T : ℕ} (hM : 0 < M) (hT : 0 < T) (m : ℕ) :
    0 < carryTreeModulus M T m := by
  rw [carryTreeModulus_eq]
  exact Nat.mul_pos (pow_pos hM m) hT

/-- Paper: b:lem-randomoffsets. The canonical low-to-high offset block list. -/
def carryOffsetBlocks {s M : ℕ} (hM : 0 < M) (T : ℕ) :
    (m : ℕ) → (Fin s → Fin (carryTreeModulus M T m)) → List (Fin s → Fin M)
  | 0, _ => []
  | m + 1, D => (fun j => (finLowHighEquiv M (carryTreeModulus M T m) hM (D j)).1) ::
      carryOffsetBlocks hM T m
        (fun j => (finLowHighEquiv M (carryTreeModulus M T m) hM (D j)).2)

/-- Paper: b:lem-randomoffsets. The offsets left in the upper block. -/
def carryUpperOffsets {s M : ℕ} (hM : 0 < M) (T : ℕ) :
    (m : ℕ) → (Fin s → Fin (carryTreeModulus M T m)) → Fin s → Fin T
  | 0, D => D
  | m + 1, D => carryUpperOffsets hM T m
      (fun j => (finLowHighEquiv M (carryTreeModulus M T m) hM (D j)).2)

/-- Paper: b:lem-randomoffsets. The remaining upper offset is the Euclidean quotient. -/
theorem carryUpperOffsets_val {s M : ℕ} (hM : 0 < M) (T m : ℕ)
    (D : Fin s → Fin (carryTreeModulus M T m)) (j : Fin s) :
    (carryUpperOffsets hM T m D j).val = (D j).val / M ^ m := by
  induction m with
  | zero => simp [carryUpperOffsets]
  | succ m ih =>
    rw [carryUpperOffsets, ih]
    change (D j).val / M / M ^ m = (D j).val / M ^ (m + 1)
    rw [Nat.div_div_eq_div_mul, pow_succ']

/-- Paper: b:lem-randomoffsets. The recursive block list consists of the ordinary radix digits. -/
theorem carryOffsetBlocks_eq_ofFn {s M : ℕ} (hM : 0 < M) (T m : ℕ)
    (D : Fin s → Fin (carryTreeModulus M T m)) :
    carryOffsetBlocks hM T m D = List.ofFn
      (fun h : Fin m => fun j => (⟨(D j).val / M ^ h.val % M, Nat.mod_lt _ hM⟩ : Fin M)) := by
  induction m with
  | zero => simp [carryOffsetBlocks]
  | succ m ih =>
    rw [carryOffsetBlocks, List.ofFn_succ, ih]
    apply congrArg₂ List.cons
    · funext j
      apply Fin.ext
      simp [finLowHighEquiv]
    · apply congrArg List.ofFn
      funext h j
      apply Fin.ext
      change (D j).val / M / M ^ h.val % M = (D j).val / M ^ (h.val + 1) % M
      rw [Nat.div_div_eq_div_mul, pow_succ']

/-- Paper: b:lem-randomoffsets. Exact complete radix-tree composition, retaining an arbitrary upper
block and continuation. -/
theorem carryOperator_eq_carryIterate {a s q : ℕ} (hq : 2 ≤ q) (b T m : ℕ)
    (hT : 0 < T) (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (D : Fin s → Fin (carryTreeModulus (q ^ b) T m))
    (f : CarryState a s → ℂ) (r : CarryState a s) :
    carryOperator (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) hT m) q w D f r =
      carryIterate (pow_pos (by omega : 0 < q) b) q w
        (carryOffsetBlocks (pow_pos (by omega : 0 < q) b) T m D)
        (carryOperator hT q w (carryUpperOffsets (pow_pos (by omega : 0 < q) b) T m D) f) r := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    let hM : 0 < q ^ b := pow_pos (by omega : 0 < q) b
    let d := fun j => (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) T m) hM (D j)).1
    let D' := fun j => (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) T m) hM (D j)).2
    have hD : D = joinCarryOffsets hM d D' := by
      funext j
      exact ((finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) T m) hM).symm_apply_apply (D j)).symm
    change carryOperator (Nat.mul_pos hM (carryTreeModulus_pos hM hT m)) q w D f r =
      carryOperator hM q w d
        (carryIterate hM q w (carryOffsetBlocks hM T m D')
          (carryOperator hT q w (carryUpperOffsets hM T m D') f)) r
    conv_lhs => rw [hD]
    rw [carryOperator_join hq b (carryTreeModulus_pos hM hT m) w hw]
    congr 1
    funext r'
    exact ih D' r'

/-- Paper: b:lem-randomoffsets. Canonical blocks of arbitrary integer offsets. -/
def canonicalCarryBlocks {s M : ℕ} (hM : 0 < M) (m : ℕ) (D : Fin s → ℕ) :
    List (Fin s → Fin M) :=
  List.ofFn fun h : Fin m => fun j => ⟨D j / M ^ h.val % M, Nat.mod_lt _ hM⟩

/-- Paper: b:lem-randomoffsets. Any divisible window has the exact radix-tree representation with a
bounded upper continuation. -/
theorem exists_carryContinuation {a s q Q : ℕ} (hq : 2 ≤ q) (b m : ℕ)
    (hQ : 0 < Q) (hdiv : (q ^ b) ^ m ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (D : Fin s → Fin Q) (f : CarryState a s → ℂ) (B : ℝ)
    (hf : ∀ r, ‖f r‖ ≤ B) :
    ∃ F : CarryState a s → ℂ, (∀ r, ‖F r‖ ≤ B) ∧
      ∀ r, carryOperator hQ q w D f r =
        carryIterate (pow_pos (by omega : 0 < q) b) q w
          (canonicalCarryBlocks (pow_pos (by omega : 0 < q) b) m (fun j => (D j).val)) F r := by
  obtain ⟨T, hQT⟩ := hdiv
  have hT : 0 < T := by
    by_contra ht
    have ht0 : T = 0 := by omega
    simp [ht0] at hQT
    omega
  have hEq : Q = carryTreeModulus (q ^ b) T m := by rw [carryTreeModulus_eq, hQT]
  clear hQT
  subst Q
  refine ⟨carryOperator hT q w (carryUpperOffsets (pow_pos (by omega : 0 < q) b) T m D) f,
    fun r => norm_carryOperator_le hT q w _ f B hf r, ?_⟩
  intro r
  rw [carryOperator_eq_carryIterate hq b T m hT w hw D f r,
    carryOffsetBlocks_eq_ofFn]
  unfold canonicalCarryBlocks
  rfl

/-- Paper: b:lem-randomoffsets. An exact finite digit-window cube average, discarding final carries.
-/
def finiteCarryCorrelation {a s Q : ℕ} (q : ℕ) (w : Fin s → ℕ → ℝ)
    (D : Fin s → Fin Q) (r : CarryState a s) : ℂ :=
  ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q, e (carryBlockPhase q w u D r)

/-- Paper: b:lem-randomoffsets. Discarding final carries gives the finite window correlation. -/
theorem finiteCarryCorrelation_eq_operator {a s Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (D : Fin s → Fin Q) (r : CarryState a s) :
    finiteCarryCorrelation q w D r = carryOperator hQ q w D (fun _ => 1) r := by
  simp only [finiteCarryCorrelation, carryOperator, finitePhaseAverage, card_carryInput, mul_one]

/-- Paper: b:lem-randomoffsets. The actual finite correlation has a radix-tree continuation of norm
at most one. -/
theorem exists_finiteCarryContinuation {a s q Q : ℕ} (hq : 2 ≤ q) (b m : ℕ)
    (hQ : 0 < Q) (hdiv : (q ^ b) ^ m ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (D : Fin s → Fin Q) :
    ∃ F : CarryState a s → ℂ, (∀ r, ‖F r‖ ≤ 1) ∧
      ∀ r, finiteCarryCorrelation q w D r =
        carryIterate (pow_pos (by omega : 0 < q) b) q w
          (canonicalCarryBlocks (pow_pos (by omega : 0 < q) b) m (fun j => (D j).val)) F r := by
  obtain ⟨F, hF, hEq⟩ := exists_carryContinuation hq b m hQ hdiv w hw D
    (fun _ => (1 : ℂ)) 1 (by intro r; simp)
  exact ⟨F, hF, fun r => (finiteCarryCorrelation_eq_operator hQ q w D r).trans (hEq r)⟩

end GelfondSarnak
