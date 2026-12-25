import GelfondSarnak.SpectralGap.GapTrShift

/-!
# The transfer operator of the periodic test

Paper: e:transfer. On `ℓ²(ℕ^S × ℕ^U × Fin d)` the transfer operator acts by
`(L g)_{a,b} = s^a u^b ∑_{c, e ≤ b} B_{c e} g_{a + c, b - e}`. It is the norm-convergent sum
over `(c, e)` of the pieces `T_{c e}`, each a finite combination of weighted partial
reindexings, so `‖T_{c e}‖ ≤ ∑ |B_{c e}|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {S U : Type} [Fintype S] [Fintype U] {d : ℕ}

/-- The index set of the transfer operator. -/
abbrev GapTrIdx (S U : Type) (d : ℕ) := (S → ℕ) × ((U → ℕ) × Fin d)

/-- The entrywise `ℓ¹` size of a matrix. -/
def gapTrEnt (B : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ i, ∑ j, ‖B i j‖

theorem gapTrEnt_nonneg (B : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ gapTrEnt B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem gapTr_norm_mono_le_one {ι : Type} [Fintype ι] (ξ : ι → ℂ) (h : ∀ α, ‖ξ α‖ ≤ 1)
    (b : ι → ℕ) : ‖gapMono ξ b‖ ≤ 1 := by
  rw [norm_gapMono]
  calc gapMono (fun α => ‖ξ α‖) b ≤ gapMono (fun _ => (1 : ℝ)) b :=
        gapMono_le _ _ (fun _ => norm_nonneg _) h b
    _ = 1 := by simp [gapMono]

/-- The weight of an elementary piece. -/
def gapTrW (sv : S → ℂ) (uv : U → ℂ) (e : U → ℕ) (i : Fin d) (x : GapTrIdx S U d) : ℂ :=
  if e ≤ x.2.1 ∧ x.2.2 = i then gapMono sv x.1 * gapMono uv x.2.1 else 0

/-- The index map of an elementary piece. -/
def gapTrPsi (c : S → ℕ) (e : U → ℕ) (j : Fin d) (x : GapTrIdx S U d) : GapTrIdx S U d :=
  (x.1 + c, (x.2.1 - e, j))

theorem gapTrRe_piece {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ}
    (hu : ∀ α, ‖uv α‖ ≤ 1) (c : S → ℕ) (e : U → ℕ) (i j : Fin d) :
    GapTrRe (gapTrPsi c e j) (gapTrW sv uv e i) := by
  refine ⟨fun x => ?_, fun x y hx hy hxy => ?_⟩
  · unfold gapTrW
    split_ifs
    · rw [norm_mul]
      have h1 := gapTr_norm_mono_le_one sv hs x.1
      have h2 := gapTr_norm_mono_le_one uv hu x.2.1
      nlinarith [norm_nonneg (gapMono sv x.1), norm_nonneg (gapMono uv x.2.1)]
    · simp
  · obtain ⟨a, b, k⟩ := x
    obtain ⟨a', b', k'⟩ := y
    unfold gapTrW at hx hy
    dsimp only at hx hy
    split_ifs at hx with hx'
    · split_ifs at hy with hy'
      · simp only [gapTrPsi, Prod.mk.injEq] at hxy
        obtain ⟨h1, h2, -⟩ := hxy
        have ha : a = a' := add_right_cancel h1
        have hb : b = b' := funext fun α => by
          have h3 : b α - e α = b' α - e α := by simpa using congrFun h2 α
          have e1 : e α ≤ b α := hx'.1 α
          have e2 : e α ≤ b' α := hy'.1 α
          omega
        have hk : k = k' := hx'.2.trans hy'.2.symm
        rw [ha, hb, hk]
      · exact absurd rfl hy
    · exact absurd rfl hx

/-- The piece `T_{c e}` of the transfer operator for the matrix `M = B_{c e}`. -/
def gapTrT {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ} (hu : ∀ α, ‖uv α‖ ≤ 1)
    (M : Matrix (Fin d) (Fin d) ℂ) (c : S → ℕ) (e : U → ℕ) :
    GapL2 (GapTrIdx S U d) →L[ℂ] GapL2 (GapTrIdx S U d) :=
  ∑ i, ∑ j, M i j • (gapTrRe_piece hs hu c e i j).op

theorem gapTrT_norm_le {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ}
    (hu : ∀ α, ‖uv α‖ ≤ 1) (M : Matrix (Fin d) (Fin d) ℂ) (c : S → ℕ) (e : U → ℕ) :
    ‖gapTrT hs hu M c e‖ ≤ gapTrEnt M := by
  unfold gapTrT gapTrEnt
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  calc ‖M i j‖ * ‖(gapTrRe_piece hs hu c e i j).op‖ ≤ ‖M i j‖ * 1 :=
        mul_le_mul_of_nonneg_left (GapTrRe.op_norm_le _) (norm_nonneg _)
    _ = ‖M i j‖ := mul_one _

theorem gapTrT_apply {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ}
    (hu : ∀ α, ‖uv α‖ ≤ 1) (M : Matrix (Fin d) (Fin d) ℂ) (c : S → ℕ) (e : U → ℕ)
    (g : GapL2 (GapTrIdx S U d)) (a : S → ℕ) (b : U → ℕ) (i : Fin d) :
    gapTrT hs hu M c e g (a, (b, i)) =
      if e ≤ b then gapMono sv a * gapMono uv b * ∑ j, M i j * g (a + c, (b - e, j))
      else 0 := by
  unfold gapTrT
  simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum,
    FunLike.coe_smul, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul,
    GapTrRe.op_apply, gapTrW, gapTrPsi]
  split_ifs with he
  · rw [Finset.mul_sum, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [he]; ring
    · intro k _ hk
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm hk]
    · simp
  · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    simp [he]

section Op

variable {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ} (hu : ∀ α, ‖uv α‖ ≤ 1)
  {B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ}
  (hB : Summable fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (B p.1 p.2))

include hB in
theorem gapTrT_summable :
    Summable fun p : (S → ℕ) × (U → ℕ) => gapTrT hs hu (B p.1 p.2) p.1 p.2 :=
  Summable.of_norm_bounded hB fun _ => gapTrT_norm_le hs hu _ _ _

/-- The transfer operator (Paper: e:transfer). -/
def gapTrL : GapL2 (GapTrIdx S U d) →L[ℂ] GapL2 (GapTrIdx S U d) :=
  ∑' p : (S → ℕ) × (U → ℕ), gapTrT hs hu (B p.1 p.2) p.1 p.2

include hB in
theorem gapTrL_norm_le : ‖gapTrL hs hu (B := B)‖ ≤ ∑' p : (S → ℕ) × (U → ℕ), gapTrEnt (B p.1 p.2) :=
  tsum_of_norm_bounded hB.hasSum fun _ => gapTrT_norm_le hs hu _ _ _

include hB in
/-- The coordinate formula of the transfer operator (Paper: e:transfer). -/
theorem gapTrL_hasSum (g : GapL2 (GapTrIdx S U d)) (a : S → ℕ) (b : U → ℕ) (i : Fin d) :
    HasSum (fun p : (S → ℕ) × (U → ℕ) =>
      if p.2 ≤ b then gapMono sv a * gapMono uv b *
        ∑ j, B p.1 p.2 i j * g (a + p.1, (b - p.2, j)) else 0) (gapTrL hs hu (B := B) g (a, (b, i))) := by
  have h := ((lp.evalCLM ℂ (fun _ : GapTrIdx S U d => ℂ) 2 (a, (b, i))).comp
    (ContinuousLinearMap.apply ℂ (GapL2 (GapTrIdx S U d)) g)).hasSum
    (gapTrT_summable hs hu hB).hasSum
  refine h.congr_fun fun _ => ?_
  exact (gapTrT_apply hs hu _ _ _ g a b i).symm

end Op

end GelfondSarnak.Spectral
