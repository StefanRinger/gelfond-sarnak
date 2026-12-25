import GelfondSarnak.SpectralGap.GapTrOp
import GelfondSarnak.SpectralGap.OpCone

/-!
# Cone data for a near-diagonal transfer operator

Paper: e:transfer, e:operator. If the transfer matrix is entrywise `κ`-close to
`diag ν` at `(0, 0)` and the diagonal multipliers `s^a u^b ν_i` avoid the annulus
`1 - 4κ < |·| < 1 + 4κ`, with only finitely many outside, then the coordinate projection onto
the large multipliers gives the data of e:operator. We write `L = Δ + E` with `Δ` the diagonal
multiplier and `‖E‖ ≤ κ`; `E` is again a transfer operator.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {S U : Type} [Fintype S] [Fintype U] {d : ℕ}

/-- The transfer matrices with `diag ν` removed at `(0, 0)`. -/
def gapTrPert (B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ) (ν : Fin d → ℂ) :
    (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ := fun c e =>
  if ((c, e) : (S → ℕ) × (U → ℕ)) = 0 then B 0 0 - Matrix.diagonal ν else B c e

/-- The diagonal multiplier. -/
def gapTrMult (sv : S → ℂ) (uv : U → ℂ) (ν : Fin d → ℂ) (x : GapTrIdx S U d) : ℂ :=
  gapMono sv x.1 * gapMono uv x.2.1 * ν x.2.2

section Perturb

variable {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ} (hu : ∀ α, ‖uv α‖ ≤ 1)
  {B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ} (ν : Fin d → ℂ)
variable (hB : Summable fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (B p.1 p.2))

theorem gapTrPert_ent (p : (S → ℕ) × (U → ℕ)) :
    gapTrEnt (gapTrPert B ν p.1 p.2) =
      (if p = 0 then gapTrEnt (B 0 0 - Matrix.diagonal ν) else 0) +
        (if p = 0 then 0 else gapTrEnt (B p.1 p.2)) := by
  obtain ⟨c, e⟩ := p
  unfold gapTrPert
  split_ifs <;> simp

include hB in
theorem gapTrPert_summable2 :
    Summable fun p : (S → ℕ) × (U → ℕ) => if p = 0 then 0 else gapTrEnt (B p.1 p.2) :=
  Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [gapTrEnt_nonneg])
    (fun p => by split_ifs <;> simp [gapTrEnt_nonneg]) hB

include hB in
theorem gapTrPert_hasSum :
    HasSum (fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (gapTrPert B ν p.1 p.2))
      (gapTrEnt (B 0 0 - Matrix.diagonal ν) +
        ∑' p : (S → ℕ) × (U → ℕ), (if p = 0 then 0 else gapTrEnt (B p.1 p.2))) := by
  have h := (hasSum_ite_eq (0 : (S → ℕ) × (U → ℕ)) (gapTrEnt (B 0 0 - Matrix.diagonal ν))).add
    (gapTrPert_summable2 hB).hasSum
  exact h.congr_fun fun p => gapTrPert_ent (B := B) ν p

include hB in
theorem gapTrPert_summable :
    Summable fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (gapTrPert B ν p.1 p.2) :=
  (gapTrPert_hasSum ν hB).summable

include hB in
/-- `L = Δ + E` coordinatewise. -/
theorem gapTrL_eq_mult_add (g : GapL2 (GapTrIdx S U d)) (x : GapTrIdx S U d) :
    gapTrL hs hu (B := B) g x =
      gapTrMult sv uv ν x * g x + gapTrL hs hu (B := gapTrPert B ν) g x := by
  obtain ⟨a, b, i⟩ := x
  have hL := gapTrL_hasSum hs hu hB g a b i
  have hE := gapTrL_hasSum hs hu (gapTrPert_summable ν hB) g a b i
  have h2 := hE.add (hasSum_ite_eq (0 : (S → ℕ) × (U → ℕ))
    (gapTrMult sv uv ν (a, (b, i)) * g (a, (b, i))))
  rw [add_comm]
  refine hL.unique (h2.congr_fun fun p => ?_)
  obtain ⟨c, e⟩ := p
  by_cases hp : ((c, e) : (S → ℕ) × (U → ℕ)) = 0
  · have hc : c = 0 := (Prod.mk_eq_zero.1 hp).1
    have he : e = 0 := (Prod.mk_eq_zero.1 hp).2
    subst hc he
    simp only [gapTrPert, hp, zero_le, ite_true, add_zero, gapTrMult,
      Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hb0 : b - 0 = b := funext fun α => by simp
    rw [hb0]
    ring
  · simp only [gapTrPert, hp, ite_false, add_zero]

end Perturb

section Cone

omit [Fintype S] [Fintype U]

variable {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ} (hu : ∀ α, ‖uv α‖ ≤ 1)
  {B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ}
  (hB : Summable fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (B p.1 p.2))

open Classical in
/-- The indicator of the large multipliers. -/
def gapTrChi (F : Set (GapTrIdx S U d)) (x : GapTrIdx S U d) : ℂ := if x ∈ F then 1 else 0

theorem gapTrRe_chi (F : Set (GapTrIdx S U d)) : GapTrRe id (gapTrChi F) := by
  refine ⟨fun x => ?_, fun x y _ _ h => h⟩
  unfold gapTrChi; split_ifs <;> simp

/-- The vectors supported in a set. -/
def gapTrSupp (F : Set (GapTrIdx S U d)) : Submodule ℂ (GapL2 (GapTrIdx S U d)) where
  carrier := {g | ∀ x, x ∉ F → g x = 0}
  zero_mem' := fun x _ => rfl
  add_mem' := fun {f g} hf hg x hx => by
    show f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := fun c f hf x hx => by
    show c * f x = 0
    rw [hf x hx, mul_zero]

theorem gapTrSupp_fin (F : Set (GapTrIdx S U d)) (hF : F.Finite) :
    FiniteDimensional ℂ (gapTrSupp F) := by
  have : Finite F := hF.to_subtype
  let f : gapTrSupp F →ₗ[ℂ] (F → ℂ) :=
    { toFun := fun g y => (g : GapL2 (GapTrIdx S U d)) y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun g h hgh => ?_
  apply Subtype.ext
  apply gapL2_ext
  intro x
  by_cases hx : x ∈ F
  · exact congrFun hgh ⟨x, hx⟩
  · rw [g.2 x hx, h.2 x hx]

end Cone

section ConeMain

variable {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ} (hu : ∀ α, ‖uv α‖ ≤ 1)
  {B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ}
  (hB : Summable fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (B p.1 p.2))

include hB in
/-- The transfer operator of a near-diagonal hyperbolic kernel carries the data of
e:operator (Paper: e:transfer). -/
theorem gapTr_cone (ν : Fin d → ℂ) (κ : ℝ) (hκ : 0 < κ) (hκ' : κ < 1 / 6)
    (hdich : ∀ a b i, ‖gapMono sv a * gapMono uv b * ν i‖ ≤ 1 - 4 * κ ∨
      1 + 4 * κ ≤ ‖gapMono sv a * gapMono uv b * ν i‖)
    (hfin : {p : GapTrIdx S U d |
      1 + 4 * κ ≤ ‖gapMono sv p.1 * gapMono uv p.2.1 * ν p.2.2‖}.Finite)
    (hsmall : gapTrEnt (B 0 0 - Matrix.diagonal ν) + ∑' p : (S → ℕ) × (U → ℕ),
      (if p = 0 then 0 else gapTrEnt (B p.1 p.2)) ≤ κ) :
    ∃ D : OpConeData (GapL2 (GapTrIdx S U d)), D.L = gapTrL hs hu (B := B) := by
  set F := {p : GapTrIdx S U d |
    1 + 4 * κ ≤ ‖gapMono sv p.1 * gapMono uv p.2.1 * ν p.2.2‖} with hF
  set P := (gapTrRe_chi F).op with hP
  set E := gapTrL hs hu (B := gapTrPert B ν) with hE
  set L := gapTrL hs hu (B := B) with hL
  have hEn : ‖E‖ ≤ κ := by
    have := gapTrL_norm_le hs hu (gapTrPert_summable ν hB)
    rw [(gapTrPert_hasSum ν hB).tsum_eq] at this
    exact this.trans hsmall
  have hEg : ∀ g, ‖E g‖ ≤ κ * ‖g‖ := fun g =>
    (E.le_opNorm g).trans (mul_le_mul_of_nonneg_right hEn (norm_nonneg g))
  have hPa : ∀ g x, P g x = gapTrChi F x * g x := fun g x => rfl
  have hLx : ∀ g x, L g x = gapTrMult sv uv ν x * g x + E g x :=
    gapTrL_eq_mult_add hs hu ν hB
  have hsplit : ∀ g : GapL2 (GapTrIdx S U d), ‖g‖ ≤ ‖P g‖ + ‖g - P g‖ := fun g => by
    calc ‖g‖ = ‖P g + (g - P g)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hPc : ∀ g : GapL2 (GapTrIdx S U d), ‖P g‖ ≤ ‖g‖ := fun g => by
    have := gapTr_norm_le_of_pointwise (u := P g) (v := g) zero_le_one fun x => by
      rw [hPa, norm_mul, one_mul]
      unfold gapTrChi; split_ifs <;> simp
    simpa using this
  have hQc : ∀ g : GapL2 (GapTrIdx S U d), ‖g - P g‖ ≤ ‖g‖ := fun g => by
    have := gapTr_norm_le_of_pointwise (u := g - P g) (v := g) zero_le_one fun x => by
      simp only [lp.coeFn_sub, Pi.sub_apply, hPa, one_mul]
      unfold gapTrChi; split_ifs <;> simp
    simpa using this
  refine ⟨⟨L, P, gapTrSupp F, gapTrSupp_fin F hfin, ?_, κ, hκ, hκ', ?_, ?_⟩, rfl⟩
  · intro g x hx
    show P g x = 0
    rw [hPa]; unfold gapTrChi; simp [hx]
  · intro g
    have h1 : (1 + 4 * κ) * ‖P g‖ ≤ ‖P (L g) - P (E g)‖ :=
      gapTr_le_norm_of_pointwise (by linarith) fun x => by
        simp only [lp.coeFn_sub, Pi.sub_apply, hPa, hLx]
        unfold gapTrChi
        split_ifs with hx
        · have e : (1 : ℂ) * (gapTrMult sv uv ν x * g x + E g x) - 1 * E g x =
              gapTrMult sv uv ν x * g x := by ring
          rw [e, norm_mul, norm_mul, norm_one, one_mul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        · simp
    have h2 : ‖P (L g) - P (E g)‖ ≤ ‖P (L g)‖ + ‖E g‖ :=
      (norm_sub_le _ _).trans (by linarith [hPc (E g)])
    have h3 := hEg g
    have h4 : κ * ‖g‖ ≤ κ * (‖P g‖ + ‖g - P g‖) := mul_le_mul_of_nonneg_left (hsplit g) hκ.le
    nlinarith
  · intro g
    have h1 : ‖(L g - P (L g)) - (E g - P (E g))‖ ≤ (1 - 4 * κ) * ‖g - P g‖ :=
      gapTr_norm_le_of_pointwise (by linarith) fun x => by
        simp only [lp.coeFn_sub, Pi.sub_apply, hPa, hLx]
        unfold gapTrChi
        split_ifs with hx
        · have e : gapTrMult sv uv ν x * g x + E g x -
              1 * (gapTrMult sv uv ν x * g x + E g x) - (E g x - 1 * E g x) = 0 := by ring
          rw [e]; simp
        · have e : gapTrMult sv uv ν x * g x + E g x -
              0 * (gapTrMult sv uv ν x * g x + E g x) - (E g x - 0 * E g x) =
              gapTrMult sv uv ν x * g x := by ring
          rw [e, norm_mul, zero_mul, sub_zero]
          have hw : ‖gapTrMult sv uv ν x‖ ≤ 1 - 4 * κ :=
            (hdich x.1 x.2.1 x.2.2).resolve_right hx
          exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    have h2 : ‖L g - P (L g)‖ ≤ ‖(L g - P (L g)) - (E g - P (E g))‖ + ‖E g - P (E g)‖ := by
      calc ‖L g - P (L g)‖ = ‖((L g - P (L g)) - (E g - P (E g))) + (E g - P (E g))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h3 := hEg g
    have h4 : κ * ‖g‖ ≤ κ * (‖P g‖ + ‖g - P g‖) := mul_le_mul_of_nonneg_left (hsplit g) hκ.le
    have h5 := hQc (E g)
    nlinarith

end ConeMain

end GelfondSarnak.Spectral
