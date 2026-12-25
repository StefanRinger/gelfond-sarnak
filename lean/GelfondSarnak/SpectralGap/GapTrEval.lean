import GelfondSarnak.SpectralGap.GapTrOp

/-!
# The transfer operator on tensors with monomial vectors

Paper: e:transfer. For `g = τ(t) ⊗ h` the transfer operator gives
`(L g)_{a,b} = (s t)^a ĥ_b` with `ĥ_b = u^b ∑_{e ≤ b} (∑_c t^c B_{c e}) h_{b - e}`, and the
generating function of `ĥ` at `x` is a Cauchy product over `ℕ^U` in the variable `y = u x`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {S U : Type} [Fintype S] [Fintype U] {d : ℕ}

variable {sv : S → ℂ} (hs : ∀ α, ‖sv α‖ ≤ 1) {uv : U → ℂ} (hu : ∀ α, ‖uv α‖ ≤ 1)
  {B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ}
  (hB : Summable fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (B p.1 p.2))

theorem gapTr_norm_mul_lt {ι : Type} (sv t : ι → ℂ) (hs : ∀ α, ‖sv α‖ ≤ 1)
    (ht : ∀ α, ‖t α‖ < 1) (α : ι) : ‖sv α * t α‖ < 1 := by
  rw [norm_mul]
  calc ‖sv α‖ * ‖t α‖ ≤ 1 * ‖t α‖ := mul_le_mul_of_nonneg_right (hs α) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact ht α

include hB in
/-- The `a`-dependence of `L (τ(t) ⊗ h)` is the monomial `(s t)^a`. -/
theorem gapTrL_tensor_scale (t : S → ℂ) (ht : ∀ α, ‖t α‖ < 1)
    (h : GapL2 ((U → ℕ) × Fin d)) (a : S → ℕ) (b : U → ℕ) (i : Fin d) :
    gapTrL hs hu (B := B) (gapTensor (gapTau t) h) (a, (b, i)) =
      gapMono (fun α => sv α * t α) a *
        gapTrL hs hu (B := B) (gapTensor (gapTau t) h) (0, (b, i)) := by
  have ha := gapTrL_hasSum hs hu hB (gapTensor (gapTau t) h) a b i
  have h0 := (gapTrL_hasSum hs hu hB (gapTensor (gapTau t) h) 0 b i).mul_left
    (gapMono (fun α => sv α * t α) a)
  refine ha.unique (h0.congr_fun fun p => ?_)
  simp only [gapTensor_apply, gapTau_apply ht, gapMono_zero, zero_add, one_mul, gapMono_mul,
    gapMono_add]
  split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [mul_zero]

omit [Fintype S] in
theorem gapTr_slice_summable {X : Type*} (f : GapL2 ((S → ℕ) × X)) :
    Summable fun q : X => ‖f (0, q)‖ ^ 2 :=
  (gapL2_summable_sq f).comp_injective (f := fun r : (S → ℕ) × X => ‖f r‖ ^ 2)
    (i := fun q : X => ((0 : S → ℕ), q)) fun _ _ h => (Prod.mk.inj h).2

/-- The slice `a = 0` of an `ℓ²` vector. -/
def gapTrSlice {X : Type*} (f : GapL2 ((S → ℕ) × X)) : GapL2 X :=
  gapL2mk (fun q => f (0, q)) (gapTr_slice_summable f)

include hB in
theorem gapTrL_tensor (t : S → ℂ) (ht : ∀ α, ‖t α‖ < 1) (h : GapL2 ((U → ℕ) × Fin d)) :
    gapTrL hs hu (B := B) (gapTensor (gapTau t) h) =
      gapTensor (gapTau fun α => sv α * t α)
        (gapTrSlice (gapTrL hs hu (B := B) (gapTensor (gapTau t) h))) := by
  apply gapL2_ext
  rintro ⟨a, b, i⟩
  rw [gapTensor_apply, gapTau_apply (gapTr_norm_mul_lt sv t hs ht)]
  exact gapTrL_tensor_scale hs hu hB t ht h a b i

section Cauchy

omit [Fintype S] in
/-- The Cauchy product over `ℕ^U` behind the evaluation identity. -/
theorem gapTr_cauchy_hasSum {P : Type*} (F : P → ℂ) (G : (U → ℕ) → ℂ) (e : P → U → ℕ)
    (hF : Summable fun p => ‖F p‖) (hG : Summable fun b => ‖G b‖) :
    HasSum (fun q : (U → ℕ) × P => if e q.2 ≤ q.1 then F q.2 * G (q.1 - e q.2) else 0)
      ((∑' p, F p) * ∑' b, G b) := by
  have hm : HasSum (fun q : P × (U → ℕ) => F q.1 * G q.2) ((∑' p, F p) * ∑' b, G b) :=
    HasSum.mul hF.of_norm.hasSum hG.of_norm.hasSum (Summable.mul_norm hF hG).of_norm
  let ρ : P × (U → ℕ) → (U → ℕ) × P := fun q => (q.2 + e q.1, q.1)
  have hρ : Function.Injective ρ := by
    rintro ⟨p, b⟩ ⟨p', b'⟩ hq
    simp only [ρ, Prod.mk.injEq] at hq
    obtain ⟨h1, rfl⟩ := hq
    have : b = b' := add_right_cancel h1
    rw [this]
  have hoff : ∀ q, q ∉ Set.range ρ →
      (if e q.2 ≤ q.1 then F q.2 * G (q.1 - e q.2) else 0) = 0 := by
    rintro ⟨b, p⟩ hq
    split_ifs with hle
    · exfalso
      apply hq
      refine ⟨(p, b - e p), ?_⟩
      simp only [ρ, Prod.mk.injEq, and_true]
      exact funext fun α => by
        have : e p α ≤ b α := hle α
        simp only [Pi.add_apply, Pi.sub_apply]
        omega
    · rfl
  refine (hρ.hasSum_iff hoff).1 (hm.congr_fun fun q => ?_)
  obtain ⟨p, b⟩ := q
  simp only [Function.comp, ρ]
  have hle : e p ≤ b + e p := fun α => by simp
  have hsub : b + e p - e p = b := funext fun α => by simp
  simp only [hle, ↓reduceIte, hsub]

end Cauchy

include hB in
/-- The evaluation identity of e:transfer: a Cauchy product in the variable `y = u x`. -/
theorem gapTrL_tensor_eval (t : S → ℂ) (ht : ∀ α, ‖t α‖ < 1) (h : GapL2 ((U → ℕ) × Fin d))
    (x : U → ℂ) (hx : ∀ α, ‖x α‖ < 1) (i : Fin d) :
    HasSum (fun b => gapMono x b *
        gapTrSlice (gapTrL hs hu (B := B) (gapTensor (gapTau t) h)) (b, i))
      (∑ j, (∑' p : (S → ℕ) × (U → ℕ), gapMono t p.1 *
          gapMono (fun α => uv α * x α) p.2 * B p.1 p.2 i j) *
        ∑' b, gapMono (fun α => uv α * x α) b * h (b, j)) := by
  have hy1 : ∀ α, ‖uv α * x α‖ < 1 := gapTr_norm_mul_lt uv x hu hx
  have hF : ∀ j, Summable fun p : (S → ℕ) × (U → ℕ) =>
      ‖gapMono t p.1 * gapMono (fun α => uv α * x α) p.2 * B p.1 p.2 i j‖ := fun j => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hB
    rw [norm_mul, norm_mul]
    have h1 := gapTr_norm_mono_le_one t (fun α => (ht α).le) p.1
    have h2 := gapTr_norm_mono_le_one _ (fun α => (hy1 α).le) p.2
    have h3 : ‖B p.1 p.2 i j‖ ≤ gapTrEnt (B p.1 p.2) := by
      unfold gapTrEnt
      refine le_trans ?_ (Finset.single_le_sum (f := fun i' => ∑ j', ‖B p.1 p.2 i' j'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j' => ‖B p.1 p.2 i j'‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)
    have h4 : ‖gapMono t p.1‖ * ‖gapMono (fun α => uv α * x α) p.2‖ ≤ 1 := by
      nlinarith [norm_nonneg (gapMono t p.1), norm_nonneg (gapMono (fun α => uv α * x α) p.2)]
    calc ‖gapMono t p.1‖ * ‖gapMono (fun α => uv α * x α) p.2‖ * ‖B p.1 p.2 i j‖
        ≤ 1 * ‖B p.1 p.2 i j‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h3
  have hG : ∀ j, Summable fun b => ‖gapMono (fun α => uv α * x α) b * h (b, j)‖ := fun j =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun b => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (gapL2_norm_apply_le h _) (norm_nonneg _))
      ((gap_summable_norm_mono _ hy1).mul_right ‖h‖)
  have hsum := hasSum_sum (s := Finset.univ) fun j _ =>
    gapTr_cauchy_hasSum (P := (S → ℕ) × (U → ℕ)) _ _ Prod.snd (hF j) (hG j)
  refine hsum.prod_fiberwise fun b => ?_
  have h0 := (gapTrL_hasSum hs hu hB (gapTensor (gapTau t) h) 0 b i).mul_left (gapMono x b)
  refine h0.congr_fun fun p => ?_
  obtain ⟨c, e⟩ := p
  simp only [gapTensor_apply, gapTau_apply ht, gapMono_zero, zero_add, one_mul]
  by_cases heb : e ≤ b
  · simp only [heb, ↓reduceIte]
    have hb : e + (b - e) = b := funext fun α => by
      have : e α ≤ b α := heb α
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    have hyb : gapMono (fun α => uv α * x α) e * gapMono (fun α => uv α * x α) (b - e) =
        gapMono uv b * gapMono x b := by
      rw [← gapMono_add, hb, gapMono_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (gapMono t c * B c e i j * h (b - e, j)) * hyb
  · simp [heb]

end GelfondSarnak.Spectral
