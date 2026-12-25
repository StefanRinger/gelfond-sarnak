import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Preparing the cuts for two slopes

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Preparing the cuts":

* "for the `d`-offsets choose, separately in each family, a common integer `0 ≤ k < c` so that
  the same two tests hold for `D + (d/c)(B_0 + Z k)` […] Indeed after division by `Z` the points
  as `k` varies form a translated `1/c`-mesh modulo one, since `(c,d) = 1`."
  (`exists_mesh_residue`: the window has length at least `Z/c`, so one mesh point lies in it);
* "Finally choose `v ∈ [0, q^R)` […] Modulo `q^b`, after normalization, this is a translated
  `1/q^R`-mesh because `e` is prime to `q`." (`exists_top_choice`: since `d` is a unit modulo
  `q^R`, the top digits of the other label can be prescribed exactly; the reference label needs
  no condition, as its controls end at the distinguished image).
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- Paper: b:two-slopes ("Preparing the cuts", choice of `v`). Since `d` is prime to `q`,
the top `R` digits `βhi + d v` modulo `q^R` take every prescribed value. -/
theorem exists_top_choice {q R d : ℕ} (hq : 2 ≤ q) (hd : Nat.Coprime d q) (βhi x : ℕ)
    (hx : x < q ^ R) : ∃ v, v < q ^ R ∧ (βhi + d * v) % q ^ R = x := by
  haveI : NeZero (q ^ R) := ⟨by positivity⟩
  have hdR : Nat.Coprime d (q ^ R) := Nat.Coprime.pow_right R hd
  let t : ZMod (q ^ R) := ((x : ZMod (q ^ R)) - (βhi : ZMod (q ^ R))) * (d : ZMod (q ^ R))⁻¹
  refine ⟨t.val, ZMod.val_lt t, ?_⟩
  rw [← Nat.mod_eq_of_lt hx, ← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val]
  have h1 := ZMod.coe_mul_inv_eq_one d hdR
  simp only [t]
  linear_combination ((x : ZMod (q ^ R)) - (βhi : ZMod (q ^ R))) * h1

/-- Paper: b:two-slopes ("Preparing the cuts", choice of `k`). For `(c, d) = 1` the
values `X + d ⌈(A + Z k)/c⌉` modulo `Z` (`0 ≤ k < c`) form a translated mesh of width `Z/c` up to
an error below `d`. Hence every window of length `W ≥ Z/c` (enlarged by `d`) is hit. -/
theorem exists_mesh_residue {c d : ℕ} (hc : 1 ≤ c) (hcd : Nat.Coprime d c) (Z X A α W : ℕ)
    (hZ : 0 < Z) (hW : Z ≤ c * W) (hwin : α + W + d ≤ Z) :
    ∃ k, k < c ∧ α ≤ (X + d * ((A + Z * k + (c - 1)) / c)) % Z ∧
      (X + d * ((A + Z * k + (c - 1)) / c)) % Z < α + W + d := by
  haveI : NeZero c := ⟨by omega⟩
  have hZz : (0 : ℤ) < Z := by exact_mod_cast hZ
  have hcz : (0 : ℤ) < c := by exact_mod_cast (show 0 < c by omega)
  -- the integer shift `Δ = c α - c X - d A` and the first mesh index above it
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℤ, Δ = (c : ℤ) * α - (c : ℤ) * X - (d : ℤ) * A := ⟨_, rfl⟩
  obtain ⟨j₀, hj₀def⟩ : ∃ j₀ : ℤ, j₀ = (Δ + Z - 1) / Z := ⟨_, rfl⟩
  have hj₀ := Int.mul_ediv_add_emod (Δ + Z - 1) (Z : ℤ)
  rw [← hj₀def] at hj₀
  have hj₀lo := Int.emod_nonneg (Δ + Z - 1) (ne_of_gt hZz)
  have hj₀hi := Int.emod_lt_of_pos (Δ + Z - 1) hZz
  have hlow : Δ ≤ (Z : ℤ) * j₀ := by linarith
  have hhigh : (Z : ℤ) * j₀ < Δ + Z := by linarith
  -- reduce `j₀` modulo `c`
  obtain ⟨j, hjdef⟩ : ∃ j : ℤ, j = j₀ % c := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀def⟩ : ∃ n₀ : ℤ, n₀ = j₀ / c := ⟨_, rfl⟩
  have hj : j + c * n₀ = j₀ := by
    rw [hjdef, hn₀def]; have := Int.mul_ediv_add_emod j₀ (c : ℤ); linarith
  have hj0 : 0 ≤ j := by rw [hjdef]; exact Int.emod_nonneg j₀ (ne_of_gt hcz)
  have hjc : j < c := by rw [hjdef]; exact Int.emod_lt_of_pos j₀ hcz
  obtain ⟨jn, hjn⟩ : ∃ jn : ℕ, (jn : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj0⟩
  have hjnc : jn < c := by omega
  have hj' : (jn : ℤ) + c * n₀ = j₀ := by rw [hjn]; exact hj
  -- choose `k` with `d k ≡ j (mod c)`
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ((jn : ZMod c) * (d : ZMod c)⁻¹).val := ⟨_, rfl⟩
  have hk : k < c := by rw [hkdef]; exact ZMod.val_lt _
  have hdk : (d * k) % c = jn := by
    have h1 := ZMod.coe_mul_inv_eq_one d hcd
    have h2 : ((d * k : ℕ) : ZMod c) = ((jn : ℕ) : ZMod c) := by
      rw [hkdef, Nat.cast_mul, ZMod.natCast_zmod_val]
      linear_combination (jn : ZMod c) * h1
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rw [h2, Nat.mod_eq_of_lt hjnc]
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = d * k / c := ⟨_, rfl⟩
  have hm : d * k = jn + c * m := by
    have := Nat.mod_add_div (d * k) c
    rw [hdk, ← hmdef] at this
    omega
  -- the ceiling `e = ⌈(A + Z k)/c⌉`
  obtain ⟨e, hedef⟩ : ∃ e : ℕ, e = (A + Z * k + (c - 1)) / c := ⟨_, rfl⟩
  have he := Nat.div_add_mod (A + Z * k + (c - 1)) c
  have her := Nat.mod_lt (A + Z * k + (c - 1)) (show 0 < c by omega)
  rw [← hedef] at he
  have helo : A + Z * k ≤ c * e := by omega
  have hehi : c * e < A + Z * k + c := by omega
  -- the value and its position
  have helo' : ((A : ℤ) + Z * k) ≤ c * e := by exact_mod_cast helo
  have hehi' : (c : ℤ) * e < A + Z * k + c := by exact_mod_cast hehi
  have hm' : (d : ℤ) * k = jn + c * m := by exact_mod_cast hm
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  have hT0 : (0 : ℤ) ≤ d * (c * e) - d * (A + Z * k) :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left helo' hd0)
  have hT1 : (d : ℤ) * (c * e) - d * (A + Z * k) ≤ c * d - d := by
    have h3 : (c : ℤ) * e - (A + Z * k) ≤ c - 1 := by omega
    have h4 := mul_le_mul_of_nonneg_left h3 hd0
    have h5 : (d : ℤ) * (c * e) - d * (A + Z * k) = d * ((c : ℤ) * e - (A + Z * k)) := by ring
    have h6 : (d : ℤ) * (c - 1) = c * d - d := by ring
    linarith
  have hid : (c : ℤ) * ((X : ℤ) + d * e) - ((c : ℤ) * α + Z * c * ((m : ℤ) - n₀)) =
      ((d : ℤ) * (c * e) - d * (A + Z * k)) + (Z * j₀ - Δ) := by
    rw [hΔ]
    linear_combination (Z : ℤ) * hm' + (Z : ℤ) * hj'
  have hW' : (Z : ℤ) ≤ c * W := by exact_mod_cast hW
  have hcV_lo : (c : ℤ) * α + Z * c * ((m : ℤ) - n₀) ≤ c * ((X : ℤ) + d * e) := by linarith
  have hcV_hi : (c : ℤ) * ((X : ℤ) + d * e) < (c : ℤ) * α + Z * c * ((m : ℤ) - n₀) + c * W + c * d := by
    linarith
  have hVlo : (α : ℤ) + Z * ((m : ℤ) - n₀) ≤ (X : ℤ) + d * e := by
    have h7 : (c : ℤ) * (α + Z * ((m : ℤ) - n₀)) = c * α + Z * c * ((m : ℤ) - n₀) := by ring
    exact le_of_mul_le_mul_left (by linarith) hcz
  have hVhi : (X : ℤ) + d * e < α + Z * ((m : ℤ) - n₀) + W + d := by
    have h7 : (c : ℤ) * (α + Z * ((m : ℤ) - n₀) + W + d) =
        c * α + Z * c * ((m : ℤ) - n₀) + c * W + c * d := by ring
    exact lt_of_mul_lt_mul_left (by linarith) hcz.le
  have hwin' : (α : ℤ) + W + d ≤ Z := by exact_mod_cast hwin
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hW0 : (0 : ℤ) ≤ W := Int.natCast_nonneg W
  have hmod : (((X + d * e) % Z : ℕ) : ℤ) = ((X : ℤ) + d * e) - Z * ((m : ℤ) - n₀) := by
    push_cast
    have h0 : (0 : ℤ) ≤ ((X : ℤ) + d * e) - Z * ((m : ℤ) - n₀) := by linarith
    have h1 : ((X : ℤ) + d * e) - Z * ((m : ℤ) - n₀) < Z := by linarith
    have hV : ((X : ℤ) + d * e) = (((X : ℤ) + d * e) - Z * ((m : ℤ) - n₀)) + Z * ((m : ℤ) - n₀) := by
      ring
    rw [hV, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
    ring
  refine ⟨k, hk, ?_, ?_⟩ <;> rw [← hedef]
  · have h8 : (α : ℤ) ≤ (((X + d * e) % Z : ℕ) : ℤ) := by rw [hmod]; linarith
    exact_mod_cast h8
  · have h8 : (((X + d * e) % Z : ℕ) : ℤ) < α + W + d := by rw [hmod]; linarith
    exact_mod_cast h8

end GelfondSarnak.Automata
