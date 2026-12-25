module

public import GelfondSarnak.Recurrence.IntegerCharacters

@[expose] public section

/-! # Counting multiples of short simultaneous returns -/

set_option autoImplicit false

noncomputable section

open Finset
open scoped BigOperators

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. A product `v*z(v)` with `1 ≤ z(v) ≤ M`
has multiplicity at most `M`. -/
theorem card_mul_image_bound (V : Finset ℕ) (z : ℕ → ℕ) (M : ℕ)
    (hz : ∀ v ∈ V, 1 ≤ z v ∧ z v ≤ M) :
    V.card ≤ (V.image (fun v => v * z v)).card * M := by
  let S := V.image (fun v => v * z v)
  have hcard := Finset.card_le_card_of_injOn (s := V) (t := S ×ˢ Finset.Icc 1 M)
    (fun v => (v * z v, z v))
    (by
      intro v hv
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_Icc.mpr (hz v hv)⟩)
    (by
      intro v hv w hw heq
      have hfirst := congrArg Prod.fst heq
      have hsecond := congrArg Prod.snd heq
      dsimp at hfirst hsecond
      rw [hsecond] at hfirst
      exact Nat.eq_of_mul_eq_mul_right (by have := (hz w hw).1; omega : 0 < z w) hfirst)
  simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, S] using hcard

/-- The periodic tent used for the normalized return law. -/
def periodicTent (ρ x : ℝ) : ℝ := max 0 (1 - circleNorm x / ρ)

/-- Paper: a:weyl-inverse, b:sp-upperdraw, b:sp-lowerdraw. -/
theorem periodicTent_nonneg (ρ x : ℝ) : 0 ≤ periodicTent ρ x := le_max_left _ _

/-- Paper: a:weyl-inverse. Every point in the inner half of the support
has tent weight at least one half. -/
theorem periodicTent_half_le {ρ x : ℝ} (hρ : 0 < ρ)
    (hx : circleNorm x ≤ ρ / 2) : (1 / 2 : ℝ) ≤ periodicTent ρ x := by
  apply le_trans _ (le_max_right _ _)
  have hdiv : circleNorm x / ρ ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  linarith

/-- Paper: a:weyl-inverse. -/
theorem periodicTent_le_one {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : periodicTent ρ x ≤ 1 := by
  apply max_le (by norm_num)
  exact sub_le_self _ (div_nonneg (circleNorm_nonneg _) hρ.le)

/-- Paper: a:weyl-inverse. A return in all coordinates has product
weight at least `2⁻ᵐ`. -/
theorem half_pow_le_prod_periodicTent {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin m → ℝ) (hx : ∀ i, circleNorm (x i) ≤ ρ / 2) :
    (1 / 2 : ℝ) ^ m ≤ ∏ i, periodicTent ρ (x i) := by
  have h := Finset.prod_le_prod₀ (s := (univ : Finset (Fin m)))
    (f := fun _ => (1 / 2 : ℝ)) (g := fun i => periodicTent ρ (x i))
    (by intro i _; norm_num) (fun i _ => periodicTent_half_le hρ (hx i))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Paper: a:weyl-inverse. A uniform short-return bound implies a lower
bound for the sum of the actual periodic tents. This is the multiplicity
step, before the final choice of the power scale. -/
theorem periodicTent_sum_lower {m k M N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (α : Fin m → ℝ)
    (hreturn : ∀ β : Fin m → ℝ, ∃ z : ℕ, 1 ≤ z ∧ z ≤ M ∧
      ∀ i, circleNorm (β i * (z : ℝ) ^ k) ≤ ρ / 2) :
    ((N / M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m ≤
      (M : ℝ) * ∑ l ∈ Finset.Icc 1 N,
        ∏ i, periodicTent ρ (α i * (l : ℝ) ^ k) := by
  classical
  choose z hzpos hzle hzreturn using fun v : ℕ => hreturn (fun i => α i * (v : ℝ) ^ k)
  let V := Finset.Icc 1 (N / M)
  let S := V.image (fun v => v * z v)
  let f (l : ℕ) : ℝ := ∏ i, periodicTent ρ (α i * (l : ℝ) ^ k)
  have hcount : ((N / M : ℕ) : ℝ) ≤ (S.card : ℝ) * M := by
    have h := card_mul_image_bound V z M (fun v _ => ⟨hzpos v, hzle v⟩)
    have h' : N / M ≤ S.card * M := by simpa [V, S] using h
    exact_mod_cast h'
  have hS : S ⊆ Finset.Icc 1 N := by
    intro l hl
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
    have hv' := Finset.mem_Icc.mp hv
    refine Finset.mem_Icc.mpr ⟨by nlinarith [hzpos v], ?_⟩
    exact (Nat.mul_le_mul hv'.2 (hzle v)).trans (Nat.div_mul_le_self N M)
  have hf (l : ℕ) : 0 ≤ f l := Finset.prod_nonneg (fun _ _ => periodicTent_nonneg _ _)
  have hgood (l : ℕ) (hl : l ∈ S) : (1 / 2 : ℝ) ^ m ≤ f l := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
    apply half_pow_le_prod_periodicTent hρ
    intro i
    have h := hzreturn v i
    simpa only [Nat.cast_mul, mul_pow, mul_assoc] using h
  have hsum : (S.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ ∑ l ∈ Finset.Icc 1 N, f l := by
    calc
      _ = ∑ _l ∈ S, (1 / 2 : ℝ) ^ m := by simp
      _ ≤ ∑ l ∈ S, f l := Finset.sum_le_sum hgood
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun l _ _ => hf l)
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  have hcount' := mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)
  dsimp only [f] at hmul
  nlinarith

end GelfondSarnak.Recurrence
