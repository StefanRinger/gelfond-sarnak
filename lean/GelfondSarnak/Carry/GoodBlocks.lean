module

public import GelfondSarnak.Carry.Isolation
public import GelfondSarnak.Carry.Radix

@[expose] public section

/-!
# Counting exceptional offset blocks

Only a one-offset counting law is used. The failed lower clearance,
upper clearance and final radix clearance form three finite sets. Their
union bound yields exactly the error proportion used in the paper.
-/

set_option autoImplicit false

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. The exceptional digits of one offset block. -/
noncomputable def badOffsetSet (a q Z H : ℕ) : Finset (Fin (Z * H)) := by
  classical
  exact Finset.univ.filter fun d => ¬GoodOffset a q Z H d.val

/-- Paper: b:lem-randomoffsets. At most `K` digits lie below `K`. -/
theorem card_fin_lt_le (n K : ℕ) :
    (Finset.univ.filter fun d : Fin n => d.val < K).card ≤ K := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun d : Fin n => d.val < K) (t := Finset.range K)
    (fun d : Fin n => d.val)
    (fun d hd => Finset.mem_range.2 (Finset.mem_filter.1 hd).2)
    (fun x _ y _ hxy => Fin.ext hxy)
  simpa using h

/-- Paper: b:lem-randomoffsets. At most `K` digits lie in a terminal interval of length `K`. -/
theorem card_fin_tail_le (n K : ℕ) :
    (Finset.univ.filter fun d : Fin n => n ≤ d.val + K).card ≤ K := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun d : Fin n => n ≤ d.val + K) (t := Finset.range K)
    (fun d : Fin n => n - 1 - d.val)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 hd).2
      have hdn := d.isLt
      apply Finset.mem_range.2
      change n - 1 - d.val < K
      omega)
    (by
      intro x _ y _ hxy
      apply Fin.ext
      have hx := x.isLt
      have hy := y.isLt
      change n - 1 - x.val = n - 1 - y.val at hxy
      omega)
  simpa using h

/-- Paper: b:lem-randomoffsets. Every residue condition is repeated in exactly `H` blocks. -/
theorem card_mod_filter {Z H : ℕ} (hZ : 0 < Z) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun d : Fin (Z * H) => p (d.val % Z)).card =
      H * (Finset.univ.filter fun r : Fin Z => p r.val).card := by
  have h := sum_residuePrefix_of_dvd (α := ℕ) hZ (show Z ∣ Z * H from ⟨H, rfl⟩)
    (fun d : Fin Z => if p d.val then 1 else 0)
  change (∑ n : Fin (Z * H), if p (n.val % Z) then (1 : ℕ) else 0) =
    (Z * H / Z) • ∑ d : Fin Z, if p d.val then (1 : ℕ) else 0 at h
  rw [Finset.sum_boole (fun n : Fin (Z * H) => p (n.val % Z)) Finset.univ,
    Finset.sum_boole (fun d : Fin Z => p d.val) Finset.univ] at h
  simpa [Nat.mul_div_cancel_left _ hZ, nsmul_eq_mul] using h

/-- Paper: b:lem-randomoffsets. A bad block fails one of three explicit integer tests. -/
theorem badOffset_iff (a q Z H d : ℕ) :
    ¬GoodOffset a q Z H d ↔
      d % Z < (a + 2) ^ 2 ∨ Z ≤ d % Z + (a + 2) ^ 2 ∨ Z * H ≤ d + q * Z := by
  constructor
  · intro hn
    by_cases hl : (a + 2) ^ 2 ≤ d % Z
    · by_cases hh : d % Z + (a + 2) ^ 2 < Z
      · by_cases ht : d + q * Z < Z * H
        · exact False.elim (hn ⟨hl, hh, ht⟩)
        · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  · intro h hg
    rcases h with h | h | h
    · have := hg.low
      omega
    · have := hg.high
      omega
    · have := hg.top
      omega

/-- Paper: b:lem-randomoffsets. The exact finite exceptional-block count used by the moment bound.
-/
theorem card_badOffsetSet_le {a q Z H : ℕ} (hZ : 0 < Z) :
    (badOffsetSet a q Z H).card ≤ 2 * (a + 2) ^ 2 * H + q * Z := by
  classical
  let K := (a + 2) ^ 2
  let B₀ := Finset.univ.filter fun d : Fin (Z * H) => d.val % Z < K
  let B₁ := Finset.univ.filter fun d : Fin (Z * H) => Z ≤ d.val % Z + K
  let B₂ := Finset.univ.filter fun d : Fin (Z * H) => Z * H ≤ d.val + q * Z
  have h₀ : B₀.card ≤ H * K := by
    dsimp [B₀]
    rw [card_mod_filter hZ (fun r => r < K)]
    exact Nat.mul_le_mul_left H (card_fin_lt_le Z K)
  have h₁ : B₁.card ≤ H * K := by
    dsimp [B₁]
    rw [card_mod_filter hZ (fun r => Z ≤ r + K)]
    exact Nat.mul_le_mul_left H (card_fin_tail_le Z K)
  have h₂ : B₂.card ≤ q * Z := card_fin_tail_le (Z * H) (q * Z)
  have hsub : badOffsetSet a q Z H ⊆ (B₀ ∪ B₁) ∪ B₂ := by
    intro d hd
    have hbad : ¬GoodOffset a q Z H d.val := (Finset.mem_filter.1 hd).2
    rcases (badOffset_iff a q Z H d.val).1 hbad with h | h | h
    · simp [B₀, B₁, B₂, K, h]
    · simp [B₀, B₁, B₂, K, h]
    · simp [B₀, B₁, B₂, h]
  calc
    (badOffsetSet a q Z H).card ≤ ((B₀ ∪ B₁) ∪ B₂).card := Finset.card_le_card hsub
    _ ≤ B₀.card + B₁.card + B₂.card :=
      (Finset.card_union_le (B₀ ∪ B₁) B₂).trans
        (Nat.add_le_add_right (Finset.card_union_le B₀ B₁) B₂.card)
    _ ≤ H * K + H * K + q * Z := Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂
    _ = 2 * (a + 2) ^ 2 * H + q * Z := by dsimp [K]; ring

end GelfondSarnak
