module

public import GelfondSarnak.Foundation.Digits
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform independent radix blocks

The explicit Mathlib equivalence identifies a residue modulo `R^m` with its `m`
base-`R` digits. The finite sum identities below make independence and uniform
prefix laws exact, without probabilistic assumptions on unrelated offsets.
-/

set_option autoImplicit false

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. Exact decoding into independent radix blocks. -/
def radixEquiv (R m : ℕ) : Fin (R ^ m) ≃ (Fin m → Fin R) := finFunctionFinEquiv.symm

/-- Paper: b:lem-randomoffsets. The decoder reads the expected quotient and remainder. -/
@[simp] theorem radixEquiv_apply_val (R m : ℕ) (n : Fin (R ^ m)) (h : Fin m) :
    (radixEquiv R m n h).val = n.val / R ^ h.val % R := rfl

/-- Paper: b:lem-randomoffsets. The inverse decoder is the usual positional sum. -/
theorem radixEquiv_symm_val (R m : ℕ) (d : Fin m → Fin R) :
    ((radixEquiv R m).symm d).val = ∑ h : Fin m, (d h).val * R ^ h.val := rfl

/-- Paper: b:lem-randomoffsets. Reindexing a uniform residue by its full digit vector. -/
theorem sum_radixEquiv {α : Type*} [AddCommMonoid α] (R m : ℕ)
    (f : (Fin m → Fin R) → α) :
    (∑ n : Fin (R ^ m), f (radixEquiv R m n)) = ∑ d : Fin m → Fin R, f d :=
  (radixEquiv R m).sum_comp f

/-- Paper: b:lem-randomoffsets. The exact product law for independent radix blocks. -/
theorem sum_radix_product {α : Type*} [CommSemiring α] (R m : ℕ)
    (f : Fin m → Fin R → α) :
    (∑ n : Fin (R ^ m), ∏ h : Fin m, f h (radixEquiv R m n h)) =
      ∏ h : Fin m, ∑ d : Fin R, f h d := by
  rw [sum_radixEquiv R m (fun d : Fin m → Fin R => ∏ h : Fin m, f h (d h))]
  exact (Fintype.prod_sum f).symm

/-- Paper: b:lem-randomoffsets. Normalized independent-block expectations factor exactly. -/
theorem uniform_radix_product (R m : ℕ) (f : Fin m → Fin R → ℝ) :
    (∑ n : Fin (R ^ m), ∏ h : Fin m, f h (radixEquiv R m n h)) / (R ^ m : ℕ) =
      ∏ h : Fin m, (∑ d : Fin R, f h d) / (R : ℝ) := by
  rw [sum_radix_product, Finset.prod_div_distrib]
  simp

/-- Paper: b:lem-randomoffsets. The low residue of an arbitrary finite interval. -/
def residuePrefix {Q : ℕ} (M : ℕ) (hM : 0 < M) (n : Fin Q) : Fin M :=
  ⟨n.val % M, Nat.mod_lt n.val hM⟩

/-- Paper: b:lem-randomoffsets. Each low residue has exactly one copy in each full block. -/
theorem sum_residuePrefix_mul {α : Type*} [AddCommMonoid α] (M k : ℕ) (hM : 0 < M)
    (f : Fin M → α) :
    (∑ n : Fin (k * M), f (residuePrefix M hM n)) = k • ∑ d : Fin M, f d := by
  rw [← (finProdFinEquiv (m := k) (n := M)).sum_comp
    (fun n : Fin (k * M) => f (residuePrefix M hM n))]
  have heq (p : Fin k × Fin M) : residuePrefix M hM (finProdFinEquiv p) = p.2 := by
    apply Fin.ext
    simp [residuePrefix, finProdFinEquiv, Nat.mod_eq_of_lt p.2.isLt]
  simp_rw [heq]
  rw [Fintype.sum_prod_type]
  simp

/-- Paper: b:lem-randomoffsets. Divisibility gives the exact low-residue counting law. -/
theorem sum_residuePrefix_of_dvd {α : Type*} [AddCommMonoid α] {M Q : ℕ}
    (hM : 0 < M) (hdiv : M ∣ Q) (f : Fin M → α) :
    (∑ n : Fin Q, f (residuePrefix M hM n)) = (Q / M) • ∑ d : Fin M, f d := by
  obtain ⟨k, hk⟩ := hdiv
  have hQ : Q = k * M := hk.trans (Nat.mul_comm M k)
  clear hk
  subst Q
  simpa [Nat.mul_div_cancel _ hM] using sum_residuePrefix_mul M k hM f

/-- Paper: b:lem-randomoffsets. A complete prefix remains uniform inside a larger divisible radix.
-/
theorem uniform_residuePrefix {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) (hdiv : M ∣ Q)
    (f : Fin M → ℝ) :
    (∑ n : Fin Q, f (residuePrefix M hM n)) / (Q : ℝ) =
      (∑ d : Fin M, f d) / (M : ℝ) := by
  obtain ⟨k, hk⟩ := hdiv
  have hQeq : Q = k * M := hk.trans (Nat.mul_comm M k)
  clear hk
  subst Q
  have hkpos : 0 < k := by nlinarith
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [sum_residuePrefix_mul]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  field_simp

/-- Paper: b:lem-randomoffsets. Decoding the complete blocks of a larger residue. -/
def radixPrefix {Q R : ℕ} (hR : 0 < R) (m : ℕ) (n : Fin Q) : Fin m → Fin R :=
  radixEquiv R m (residuePrefix (R ^ m) (pow_pos hR m) n)

/-- Paper: b:lem-randomoffsets. Truncating the high digits does not change a low digit. -/
theorem mod_pow_div_pow_mod {R m h : ℕ} (hh : h < m) (n : ℕ) :
    (n % R ^ m) / R ^ h % R = n / R ^ h % R := by
  have heq : m = h + (m - h) := (Nat.add_sub_of_le hh.le).symm
  rw [heq, pow_add, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self R (by omega))

/-- Paper: b:lem-randomoffsets. Prefix blocks have the original digit formula. -/
@[simp] theorem radixPrefix_apply_val {Q R : ℕ} (hR : 0 < R) (m : ℕ)
    (n : Fin Q) (h : Fin m) :
    (radixPrefix hR m n h).val = n.val / R ^ h.val % R := by
  exact mod_pow_div_pow_mod h.isLt n.val

/-- Paper: b:lem-randomoffsets. Uniform prefixes have the full product law when their length divides
the larger radix. -/
theorem uniform_radixPrefix_product {Q R m : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hdiv : R ^ m ∣ Q) (f : Fin m → Fin R → ℝ) :
    (∑ n : Fin Q, ∏ h : Fin m, f h (radixPrefix hR m n h)) / (Q : ℝ) =
      ∏ h : Fin m, (∑ d : Fin R, f h d) / (R : ℝ) := by
  calc
    (∑ n : Fin Q, ∏ h : Fin m, f h (radixPrefix hR m n h)) / (Q : ℝ) =
        (∑ n : Fin (R ^ m), ∏ h : Fin m, f h (radixEquiv R m n h)) / (R ^ m : ℕ) := by
      simpa only [radixPrefix] using
        uniform_residuePrefix (pow_pos hR m) hQ hdiv
          (fun n : Fin (R ^ m) => ∏ h : Fin m, f h (radixEquiv R m n h))
    _ = _ := uniform_radix_product R m f

end GelfondSarnak
