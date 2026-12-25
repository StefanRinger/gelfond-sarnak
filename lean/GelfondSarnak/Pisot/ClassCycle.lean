import GelfondSarnak.Pisot.BandChain

/-!
# Cyclic orders on finite classes (Appendix E, proof of Proposition `d:pisot-integer-change`)

"Give every finite class a cyclic order. Choose a power of its cycle independently at every
center. … Average independently over uniform cycle powers, using a common multiple of all class
sizes."

* `cyc 𝒞 w c`: the `c`-th successor of `w ∈ 𝒞` in the canonical cyclic order of the finite set
  `𝒞` (from `Finset.equivFin`); `uncyc` inverts it (`uncyc_cyc`).
* `avg_cyc`: for `|𝒞| ∣ P` the uniform average over `c < P` of `f (cyc 𝒞 w c)` is the class mean
  of `f`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

open Finset

section Cycle

variable {α : Type} [DecidableEq α]

/-- The `c`-th successor of `w` in the canonical cyclic order of `𝒞` (`w` itself if `w ∉ 𝒞`). -/
def cyc (𝒞 : Finset α) (w : α) (c : ℕ) : α :=
  if h : w ∈ 𝒞 then
    (𝒞.equivFin.symm ⟨((𝒞.equivFin ⟨w, h⟩ : ℕ) + c) % 𝒞.card,
      Nat.mod_lt _ (Finset.card_pos.2 ⟨w, h⟩)⟩ : α)
  else w

/-- The `c`-th predecessor. -/
def uncyc (𝒞 : Finset α) (w : α) (c : ℕ) : α :=
  if h : w ∈ 𝒞 then
    (𝒞.equivFin.symm ⟨((𝒞.equivFin ⟨w, h⟩ : ℕ) + (𝒞.card - c % 𝒞.card)) % 𝒞.card,
      Nat.mod_lt _ (Finset.card_pos.2 ⟨w, h⟩)⟩ : α)
  else w

theorem cyc_mem {𝒞 : Finset α} {w : α} (h : w ∈ 𝒞) (c : ℕ) : cyc 𝒞 w c ∈ 𝒞 := by
  unfold cyc
  rw [dif_pos h]
  exact Subtype.property _

theorem cyc_of_not_mem {𝒞 : Finset α} {w : α} (h : w ∉ 𝒞) (c : ℕ) : cyc 𝒞 w c = w := by
  unfold cyc; rw [dif_neg h]

theorem cyc_singleton (w : α) (c : ℕ) : cyc {w} w c = w := by
  have := cyc_mem (Finset.mem_singleton_self w) c
  exact Finset.mem_singleton.1 this

theorem uncyc_cyc {𝒞 : Finset α} {w : α} (h : w ∈ 𝒞) (c : ℕ) : uncyc 𝒞 (cyc 𝒞 w c) c = w := by
  have hm := cyc_mem h c
  unfold uncyc
  rw [dif_pos hm]
  have hk : 0 < 𝒞.card := Finset.card_pos.2 ⟨w, h⟩
  have e1 : 𝒞.equivFin ⟨cyc 𝒞 w c, hm⟩ =
      ⟨((𝒞.equivFin ⟨w, h⟩ : ℕ) + c) % 𝒞.card, Nat.mod_lt _ hk⟩ := by
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    apply Subtype.ext
    simp only [cyc, dif_pos h]
  have e2 : ((((𝒞.equivFin ⟨w, h⟩ : ℕ) + c) % 𝒞.card) + (𝒞.card - c % 𝒞.card)) % 𝒞.card =
      (𝒞.equivFin ⟨w, h⟩ : ℕ) := by
    have hw : ((𝒞.equivFin ⟨w, h⟩ : Fin 𝒞.card) : ℕ) < 𝒞.card := Fin.isLt _
    have hc : c % 𝒞.card < 𝒞.card := Nat.mod_lt _ hk
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show ((𝒞.equivFin ⟨w, h⟩ : ℕ) + c) + (𝒞.card - c % 𝒞.card) =
      (𝒞.equivFin ⟨w, h⟩ : ℕ) + 𝒞.card * (c / 𝒞.card + 1) by
        have := Nat.div_add_mod c 𝒞.card
        rw [Nat.mul_add, Nat.mul_one]
        omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  have key : (⟨((𝒞.equivFin ⟨cyc 𝒞 w c, hm⟩ : ℕ) + (𝒞.card - c % 𝒞.card)) % 𝒞.card,
      Nat.mod_lt _ hk⟩ : Fin 𝒞.card) = 𝒞.equivFin ⟨w, h⟩ := by
    apply Fin.ext
    simp only
    rw [e1]
    exact e2
  rw [key, Equiv.symm_apply_apply]

/-- A rotation of `{0, …, k − 1}` does not change a sum. -/
theorem sum_range_rot {E : Type*} [AddCommMonoid E] (g : ℕ → E) {k : ℕ} (a : ℕ) :
    ∑ c ∈ range k, g ((a + c) % k) = ∑ i ∈ range k, g i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  haveI : NeZero k := ⟨hk.ne'⟩
  rw [← Fin.sum_univ_eq_sum_range (fun c => g ((a + c) % k)), ← Fin.sum_univ_eq_sum_range g]
  have := Equiv.sum_comp (Equiv.addRight (⟨a % k, Nat.mod_lt _ hk⟩ : Fin k)) (fun i : Fin k => g i)
  rw [← this]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [Equiv.coe_addRight, Fin.val_add]
  rw [Nat.add_comm (c : ℕ), Nat.mod_add_mod]

theorem sum_range_mul_mod {E : Type*} [AddCommMonoid E] (g : ℕ → E) (k a : ℕ) :
    ∀ r : ℕ, ∑ c ∈ range (k * r), g ((a + c) % k) = r • ∑ i ∈ range k, g i
  | 0 => by simp
  | r + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul_mod g k a r, succ_nsmul]
    congr 1
    rw [← sum_range_rot g a]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [show a + (k * r + c) = (a + c) + k * r by ring, Nat.add_mul_mod_self_left]

/-- Paper, Appendix E, proof of `d:pisot-integer-change` ("Average independently over uniform
cycle powers, using a common multiple of all class sizes"): the uniform average over `c < P` of
`f (cyc 𝒞 w c)` is the class mean. -/
theorem avg_cyc {E : Type*} [AddCommGroup E] [Module ℂ E] {𝒞 : Finset α} {w : α} (h : w ∈ 𝒞)
    {P : ℕ} (hP : 0 < P) (hdvd : 𝒞.card ∣ P) (f : α → E) :
    ((P : ℂ))⁻¹ • ∑ c : Fin P, f (cyc 𝒞 w c) = ((𝒞.card : ℂ))⁻¹ • ∑ w' ∈ 𝒞, f w' := by
  obtain ⟨r, hr⟩ := hdvd
  have hk : 0 < 𝒞.card := Finset.card_pos.2 ⟨w, h⟩
  set e := 𝒞.equivFin
  set a : ℕ := (e ⟨w, h⟩ : ℕ)
  set g : ℕ → E := fun i => if hi : i < 𝒞.card then f (e.symm ⟨i, hi⟩) else 0 with hg
  have hcyc : ∀ c : ℕ, f (cyc 𝒞 w c) = g ((a + c) % 𝒞.card) := by
    intro c
    simp only [hg, Nat.mod_lt _ hk, dif_pos, cyc, dif_pos h]
    rfl
  have h1 : ∑ c : Fin P, f (cyc 𝒞 w c) = r • ∑ i ∈ range 𝒞.card, g i := by
    rw [Fin.sum_univ_eq_sum_range (fun c => f (cyc 𝒞 w c)), hr]
    simp only [hcyc]
    exact sum_range_mul_mod g _ a r
  have h2 : ∑ i ∈ range 𝒞.card, g i = ∑ w' ∈ 𝒞, f w' := by
    rw [← Fin.sum_univ_eq_sum_range g, ← Finset.sum_coe_sort 𝒞]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg, dif_pos i.isLt]
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, mul_zero] at hr; omega
    · exact h0
  rw [h1, h2, hr, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul, mul_inv, mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hr0.ne' : (r : ℂ) ≠ 0), mul_one]

end Cycle

end

end GelfondSarnak.Pisot
