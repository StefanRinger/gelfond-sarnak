import GelfondSarnak.PisotNumeration.CUpTLeafElim

/-!
# The leaf iteration

Paper: c:upper-tree, "Cancellation and marginal laws". Downward induction over the leaves:
at stage `k` the `2^{A - o_k}`-th power of the stage mean is bounded by the remaining history
expectation of the lower mean plus `(K - k) Z err`. At stage `0` this is the main inequality of
the leaf system with the inserted point `X'`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

theorem cupT_real_add_const {α : Type*} [Fintype α] (p : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    p.real (fun x => f x + c) = p.real f + c := by
  rw [FiniteLaw.real_add, FiniteLaw.real_const]

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)
variable {ng d : ℕ} (Dt : CUpTData ι ng nS d) (Fl : Fin ng → Fin nS → ℝ → ℂ)
variable {s : ℕ} {R : ι → ℕ} {σ : Fin L.K → ι → ℝ} {δ : Fin L.K → ℝ} {errL : ℝ}

/-- The loss factor of one leaf. -/
def Zf : ℝ := (2 : ℝ) ^ L.AT d₀ * 2 ^ (2 ^ L.AT d₀)

theorem errL_nonneg (H : L.Hyp d₀ Dt s R σ δ errL) : 0 ≤ errL := by
  have h := H.herr ⟨0, L.hK⟩
  have h1 : 0 ≤ ((2 : ℝ) ^ L.off d₀ (0 : ℕ) * nS) * ∑ b, (2 : ℝ) ^ (L.na d₀ (0 : ℕ) - 1) *
      (2 * (d * (80 * ((s : ℝ) + 1) * σ ⟨0, L.hK⟩ b))) := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro b _
    have : 0 ≤ σ ⟨0, L.hK⟩ b := le_trans (by positivity) (H.hσ _ b)
    positivity
  have h2 := vdError_nonneg (L.na d₀ (0 : ℕ)) (L.r ⟨0, L.hK⟩ * L.Bl ⟨0, L.hK⟩) (L.Y ⟨0, L.hK⟩)
  simp only at h
  linarith

theorem norm_stage_le (H : L.Hyp d₀ Dt s R σ δ errL) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1) (k : ℕ)
    (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B)) :
    ‖L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl k ι0 (L.mergeL k ω ω') pre)‖ ≤ 1 :=
  FiniteLaw.norm_complex_le_const _ _ _ (fun _ =>
    L.norm_V_le d₀ Dt Fl H.hT (fun b j y => (H.hunit b j y).le) hFl _ _ _ _)

/-- Paper: c:upper-tree, one step of the downward induction over the leaves. -/
theorem stage_step (H : L.Hyp d₀ Dt s R σ δ errL) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1)
    (e : Fin L.K) (Ek : ℝ)
    (IH : ∀ (ι0 : L.Int), L.intLaw.weight ι0 ≠ 0 → ∀ (ω : L.LeafV)
      (pre : List (Fin L.B × Fin L.B)), pre.length = L.off d₀ (e.val + 1) → L.Adm d₀ pre →
      ‖L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl (e.val + 1) ι0
        (L.mergeL (e.val + 1) ω ω') pre)‖ ^ (2 ^ (L.AT d₀ - L.off d₀ (e.val + 1))) ≤
        L.W d₀ Dt Fl (e.val + 1) ι0 ω pre + Ek)
    (ι0 : L.Int) (hι0 : L.intLaw.weight ι0 ≠ 0) (ω : L.LeafV)
    (pre : List (Fin L.B × Fin L.B)) (hlen : pre.length = L.off d₀ e.val)
    (hadm : L.Adm d₀ pre) :
    ‖L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl e.val ι0 (L.mergeL e.val ω ω') pre)‖ ^
      (2 ^ (L.AT d₀ - L.off d₀ e.val)) ≤
      L.W d₀ Dt Fl e.val ι0 ω pre + Ek + L.Zf d₀ * errL := by
  set M := L.AT d₀ - L.off d₀ (e.val + 1) with hM
  set X := ‖L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl e.val ι0 (L.mergeL e.val ω ω') pre)‖
  let U : (Fin (L.na d₀ e) → Fin (L.Bl e) × Fin (L.Bl e)) → Fin (L.Y e) → ℝ := fun v n =>
    ‖L.leafLaw.complex (fun ω'' => L.V d₀ Dt Fl (e.val + 1) ι0
      (L.mergeL (e.val + 1) (Function.update ω e n) ω'') (pre ++ L.newPairs d₀ e v))‖
  set u := (L.blockLaw d₀ e ι0 ω pre).real (fun v =>
    (FiniteLaw.uniform (Fin (L.Y e))).real (fun n => U v n))
  have hX0 : 0 ≤ X := norm_nonneg _
  have hX1 : X ≤ 1 := L.norm_stage_le d₀ Dt Fl H hFl _ _ _ _
  have hU0 : ∀ v n, 0 ≤ U v n := fun v n => norm_nonneg _
  have hU1 : ∀ v n, U v n ≤ 1 := fun v n => L.norm_stage_le d₀ Dt Fl H hFl _ _ _ _
  have hu0 : 0 ≤ u := FiniteLaw.real_nonneg _ (fun v => FiniteLaw.real_nonneg _ (hU0 v))
  have hu1 : u ≤ 1 := FiniteLaw.real_le_const _ _ (fun v => FiniteLaw.real_le_const _ _ (hU1 v))
  have hel := L.elim_leaf d₀ Dt Fl H hFl e ι0 hι0 ω pre hlen hadm
  have herr0 := L.errL_nonneg d₀ Dt H
  have hpow : X ^ (2 ^ (L.AT d₀ - L.off d₀ e.val)) = (X ^ (2 ^ L.na d₀ e)) ^ (2 ^ M) := by
    rw [L.AT_sub d₀ e, pow_add, pow_mul]
  have h1 : (X ^ (2 ^ L.na d₀ e)) ^ (2 ^ M) ≤ u ^ (2 ^ M) + (2 ^ M : ℕ) * 2 ^ (2 ^ M) * errL :=
    cupT_pow_le_of_le _ (pow_nonneg hX0 _) (pow_le_one₀ hX0 hX1) hu0 hu1 herr0 hel
  have h2 : u ^ (2 ^ M) ≤ (L.blockLaw d₀ e ι0 ω pre).real (fun v =>
      (FiniteLaw.uniform (Fin (L.Y e))).real (fun n => U v n ^ (2 ^ M))) := by
    refine (FiniteLaw.real_twoPow_le _ _
      (fun v => FiniteLaw.real_nonneg _ (hU0 v)) M).trans ?_
    exact FiniteLaw.real_mono _ (fun v => FiniteLaw.real_twoPow_le _ _ (hU0 v) M)
  have h3 : (L.blockLaw d₀ e ι0 ω pre).real (fun v =>
      (FiniteLaw.uniform (Fin (L.Y e))).real (fun n => U v n ^ (2 ^ M))) ≤
      L.W d₀ Dt Fl e.val ι0 ω pre + Ek := by
    rw [L.W_split d₀ Dt Fl e ι0 ω pre hlen]
    have : ∀ v, (FiniteLaw.uniform (Fin (L.Y e))).real (fun n => U v n ^ (2 ^ M)) ≤
        (FiniteLaw.uniform (Fin (L.Y e))).real (fun n =>
          L.W d₀ Dt Fl (e.val + 1) ι0 (Function.update ω e n) (pre ++ L.newPairs d₀ e v)) + Ek := by
      intro v
      rw [← cupT_real_add_const]
      refine FiniteLaw.real_mono _ (fun n => ?_)
      exact IH ι0 hι0 _ _ (by rw [List.length_append, hlen, newPairs_length]; rfl)
        (L.adm_append d₀ pre hadm e hlen v)
    refine (FiniteLaw.real_mono _ this).trans ?_
    rw [cupT_real_add_const]
  have h4 : ((2 ^ M : ℕ) : ℝ) * 2 ^ (2 ^ M) ≤ L.Zf d₀ := by
    unfold Zf
    have hMle : M ≤ L.AT d₀ := by omega
    push_cast
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hMle)
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hMle))
      (by positivity) (by positivity)
  rw [hpow]
  nlinarith

/-- Paper: c:upper-tree, the downward induction over the leaves. -/
theorem stage_claim (H : L.Hyp d₀ Dt s R σ δ errL) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1) :
    ∀ m : ℕ, m ≤ L.K → ∀ (ι0 : L.Int), L.intLaw.weight ι0 ≠ 0 → ∀ (ω : L.LeafV)
      (pre : List (Fin L.B × Fin L.B)), pre.length = L.off d₀ (L.K - m) → L.Adm d₀ pre →
      ‖L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl (L.K - m) ι0
        (L.mergeL (L.K - m) ω ω') pre)‖ ^ (2 ^ (L.AT d₀ - L.off d₀ (L.K - m))) ≤
        L.W d₀ Dt Fl (L.K - m) ι0 ω pre + m * (L.Zf d₀ * errL)
  | 0, _, ι0, _, ω, pre, _, _ => by
    have htw : Dt.tw.totalDegree < L.AT d₀ := by
      have h1 : L.na d₀ (0 : ℕ) ≤ L.AT d₀ :=
        le_trans (Nat.le_add_left _ _) (cupTOff_strict (L.cc) d₀ (show 0 < L.K from L.hK))
      have h2 : d₀ + 1 ≤ L.na d₀ (0 : ℕ) := by simp [na, cupTA]
      have := H.htw
      omega
    simp only [Nat.sub_zero, CharP.cast_eq_zero, zero_mul, add_zero]
    rw [L.last_stage d₀ Dt Fl htw ι0 ω pre]
  | m + 1, hm, ι0, hι0, ω, pre, hlen, hadm => by
    have hlt : L.K - (m + 1) < L.K := by have := L.hK; omega
    let e : Fin L.K := ⟨L.K - (m + 1), hlt⟩
    have he1 : e.val + 1 = L.K - m := by simp only [e]; omega
    have IH := stage_claim H hFl m (by omega)
    rw [← he1] at IH
    have h := L.stage_step d₀ Dt Fl H hFl e (m * (L.Zf d₀ * errL)) IH ι0 hι0 ω pre hlen hadm
    push_cast
    linarith

theorem hist_mean (xOf : L.Base → ℤ) (F : L.Base → List (Fin L.B × Fin L.B) → ℝ) :
    (L.hist d₀ xOf).mean F = L.intLaw.real (fun ι0 => L.leafLaw.real (fun ω =>
      cupSeqMean (L.AT d₀) (L.histLaw d₀ (ι0, ω)) (F (ι0, ω)))) :=
  FiniteLaw.prod_real _ _ _

/-- Paper: c:upper-tree, the main inequality of a leaf system at the inserted point:
`|𝔼 X'-mean|^{2^A} ≤ 𝔼_history |lower mean| + K Z err`. -/
theorem leaf_main (H : L.Hyp d₀ Dt s R σ δ errL) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1)
    (xOf : L.Base → ℤ) :
    ‖(L.intLaw.prod L.leafLaw).complex (fun bs =>
        cupMean Dt.T (fun t => L.G Dt Fl 0 (L.Xp bs) t))‖ ^ (2 ^ L.AT d₀) ≤
      (L.hist d₀ xOf).mean (fun bs pairs =>
        cupLowerMean Dt.T Dt.dst Dt.P Fl ((L.hist d₀ xOf).point bs pairs)) +
      L.K * (L.Zf d₀ * errL) := by
  rw [FiniteLaw.prod_complex]
  refine (FiniteLaw.norm_complex_twoPow_le _ _ _).trans ?_
  have hm := L.hist_mean d₀ xOf (fun bs pairs =>
    cupLowerMean Dt.T Dt.dst Dt.P Fl ((L.hist d₀ xOf).point bs pairs))
  erw [hm, ← cupT_real_add_const]
  refine FiniteLaw.real_mono_on_support _ (fun ι0 hι0 => ?_)
  let ω0 : L.LeafV := fun e => ⟨0, L.hY e⟩
  have h := L.stage_claim d₀ Dt Fl H hFl L.K le_rfl ι0 hι0 ω0 [] (by simp [cupTOff]) (L.adm_nil d₀)
  simp only [Nat.sub_self] at h
  have hoff0 : L.off d₀ 0 = 0 := rfl
  rw [hoff0, Nat.sub_zero] at h
  have hV : ∀ ω' : L.LeafV, L.V d₀ Dt Fl 0 ι0 (L.mergeL 0 ω0 ω') [] =
      cupMean Dt.T (fun t => L.G Dt Fl 0 (L.Xp (ι0, ω')) t) := by
    intro ω'
    unfold V
    rw [mergeL_zero]
    congr 1; funext t
    haveI : IsEmpty (Fin (L.off d₀ 0)) := by change IsEmpty (Fin 0); infer_instance
    rw [Fintype.prod_unique]
    have hc : ∀ σ : Fin (L.off d₀ 0) → Bool, ∀ z : ℂ, cupConj σ z = z := by
      intro σ z; unfold cupConj
      have : (Finset.univ.filter fun k => σ k = true).card = 0 := by
        simp
      rw [this]; simp
    rw [hc]
    congr 1
  simp only [hV] at h
  refine h.trans (le_of_eq ?_)
  unfold W
  rw [hoff0, Nat.sub_zero]
  simp only [mergeL_zero, List.nil_append]
  refine congrArg (· + _) ?_
  refine congrArg L.leafLaw.real (funext fun ω' => ?_)
  refine congrArg (cupSeqMean (L.AT d₀) (L.histLaw d₀ (ι0, ω'))) (funext fun pairs => ?_)
  unfold lowerAt
  refine congrArg (cupLowerMean Dt.T Dt.dst Dt.P Fl) (funext fun σ' => ?_)
  rw [L.pt_K d₀]
  rfl

end CUpTLeaf

end GelfondSarnak.PisotNumeration
