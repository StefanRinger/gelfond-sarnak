import GelfondSarnak.LocalLaws.BlockCubeGood
import GelfondSarnak.LocalLaws.BlockCubeDefect
import GelfondSarnak.LocalLaws.FibAvgBound

/-!
# Block cube: the bound of order two for one defect

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`: for the cube integrand of
order two `G(u) = B(u₁) 𝒞B(u₁ + u₀) 𝒞B(u₂) B(u₂ + u₀)` and the block classes of the defect
patterns, Lemma `cllt:fibonacci-block-averaging` (`fibBlockAveragingBound_holds`) gives
`𝔼 |∫ G| ≤ C exp(-λ ‖θ₀ d‖² W)`.

* `bc_ok_mk`: the data of a defect satisfy `BcOK` at every centre;
* `bcK`: the centres `k₀ + j (2B + 1)`;
* `bc_two`: the bound of order two.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

/-! ### The data of a defect -/

lemma bc_sum_rel {c c' : ℤ → ℕ} {E : ℕ} (hc : ∀ t, c t ≠ 0 → -(E : ℤ) ≤ t ∧ t < E)
    (hc' : ∀ t, c' t ≠ 0 → -(E : ℤ) ≤ t ∧ t < E) {t : ℤ} (ht : -(E : ℤ) ≤ t ∧ t < E)
    (h : fibPhys c = fibPhys c' + φ ^ t) {k : ℕ} (hk : E + 1 ≤ k) :
    fibcBk k c = fibcBk k c' + Nat.fib ((k : ℤ) + t).toNat := by
  set s : Finset ℤ := Ico (-(E : ℤ)) E
  have hs : ∀ t, c t ≠ 0 → t ∈ s := fun t h => mem_Ico.mpr (hc t h)
  have hs' : ∀ t, c' t ≠ 0 → t ∈ s := fun t h => mem_Ico.mpr (hc' t h)
  have hone : ∀ i, fibcOne t i ≠ 0 → i ∈ s := fun i hi => by
    have := mem_singleton.mp (fibc_one_supp t i hi); subst this; exact mem_Ico.mpr ht
  have hsum : ∀ i, (c' + fibcOne t) i ≠ 0 → i ∈ s := fun i hi => by
    by_cases h1 : c' i = 0
    · simp only [Pi.add_apply, h1, zero_add] at hi; exact hone i hi
    · exact hs' i h1
  have hph : fibPhys c = fibPhys (c' + fibcOne t) := by
    rw [fibc_phys_add hs' hone, fibc_phys_one, h]
  rw [fibc_bk_eq hs hsum (n := E) (fun t ht => (mem_Ico.mp ht).1) hph hk, fibc_bk_add hs' hone,
    fibc_bk_one]

/-- Paper: cllt:blockcube. The data of a defect satisfy the conditions at every centre. -/
lemma bc_ok_mk {m : ℕ} (p : BcPar) (hfin : ∀ i, FibFinWord (p.e i))
    (hsupp : ∀ i t, p.e i t ≠ 0 → -(p.E : ℤ) ≤ t ∧ t < p.E)
    (h1 : fibPhys (p.e 1) = fibPhys (p.e 0) + φ ^ (-(p.L : ℤ)))
    (h2 : fibPhys (p.e 2) = fibPhys (p.e 0) + 1) (h3 : fibPhys (p.e 3) = fibPhys (p.e 1) + 1)
    (hU' : 1 ≤ p.U') (hU : p.U' ≤ p.U) (hE : p.U ≤ p.E₁) (hUm : p.U' + m ≤ p.U)
    (hEE : p.E + m + 2 ≤ p.E₁) (hL : p.L + 1 ≤ p.E) {κ : ℕ} (hκ : p.E₁ + 1 ≤ κ) :
    BcOK m p κ where
  hU' := hU'
  hU := hU
  hE := hE
  hUm := hUm
  hEE := hEE
  hL := hL
  hκ := hκ
  fin := hfin
  supp := hsupp
  sum1 := by
    rw [bc_sum_rel (hsupp 1) (hsupp 0) (t := -(p.L : ℤ)) (by omega) h1 (by omega)]
    congr 2; omega
  sum2 := by
    rw [bc_sum_rel (hsupp 2) (hsupp 0) (t := 0) (by omega) (by rw [h2, zpow_zero]) (by omega)]
    congr 2
  sum3 := by
    rw [bc_sum_rel (hsupp 3) (hsupp 1) (t := 0) (by omega) (by rw [h3, zpow_zero]) (by omega)]
    congr 2

/-! ### The centres -/

/-- The centres `k₀ + j (2B + 1)` with `k + B ≤ W`. -/
def bcK (B k₀ W : ℕ) : Finset ℕ :=
  (range ((W + B + 1 - k₀) / (2 * B + 1))).image fun j => k₀ + j * (2 * B + 1)

lemma bc_K_mem {B k₀ W k : ℕ} (hk : k ∈ bcK B k₀ W) : k₀ ≤ k ∧ k + B ≤ W := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
  have hj' := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * B + 1)).mp (mem_range.mp hj)
  rw [Nat.succ_mul] at hj'
  generalize j * (2 * B + 1) = X at *
  omega

lemma bc_K_sep {B k₀ W k k' : ℕ} (hk : k ∈ bcK B k₀ W) (hk' : k' ∈ bcK B k₀ W) (hne : k ≠ k') :
    k + (2 * B + 1) ≤ k' ∨ k' + (2 * B + 1) ≤ k := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hk
  obtain ⟨j', _, rfl⟩ := mem_image.mp hk'
  rcases lt_trichotomy j j' with h | h | h
  · left
    have : (j + 1) * (2 * B + 1) ≤ j' * (2 * B + 1) := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this; omega
  · exact absurd (by rw [h]) hne
  · right
    have : (j' + 1) * (2 * B + 1) ≤ j * (2 * B + 1) := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this; omega

lemma bc_K_card (B k₀ W : ℕ) : W ≤ (bcK B k₀ W).card * (2 * B + 1) + k₀ + B := by
  unfold bcK
  rw [card_image_of_injective _ fun j j' h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * B + 1) (Nat.add_left_cancel h), card_range]
  have h1 := Nat.div_add_mod (W + B + 1 - k₀) (2 * B + 1)
  have h2 := Nat.mod_lt (W + B + 1 - k₀) (by omega : 2 * B + 1 > 0)
  rw [mul_comm] at h1
  generalize (W + B + 1 - k₀) / (2 * B + 1) * (2 * B + 1) = X at *
  omega

/-! ### The integrand -/

variable {R : ℕ}

/-- The offsets with the reference offset set to `0`. -/
def bcZ (c : Fin (R + 1) → ℝ) : Fin (R + 1) → ℝ := fun s => if s = 0 then 0 else c s

lemma bc_Z_zero (c : Fin (R + 1) → ℝ) : bcZ c 0 = 0 := by simp [bcZ]

lemma bc_Z_ne (c : Fin (R + 1) → ℝ) {s : Fin (R + 1)} (hs : s ≠ 0) : bcZ c s = c s := by
  simp [bcZ, hs]

lemma bc_Z_measurable : Measurable (bcZ : (Fin (R + 1) → ℝ) → Fin (R + 1) → ℝ) :=
  Measurable.of_eval fun s => by
    unfold bcZ
    by_cases hs : s = 0
    · simp only [hs, ite_true]; exact measurable_const
    · simp only [hs, ite_false]; exact measurable_pi_apply s

lemma bc_B_measurable_comp {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ)
    (θ : ι → ℝ) (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) {α : Type*} [MeasurableSpace α]
    {cf : α → ι → ℝ} {tf : α → ℝ} (hc : Measurable cf) (ht : Measurable tf) :
    Measurable fun a => bcB m F W θ b (cf a) (tf a) := by
  unfold bcB
  exact Finset.measurable_prod _ fun i _ => (bc_H_measurable m F W (θ i) (b i)).comp
    (ht.add ((measurable_pi_apply i).comp hc))

lemma bc_G_measurable_comp {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ)
    (θ : ι → ℝ) (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) {α : Type*} [MeasurableSpace α]
    {cf : α → ι → ℝ} {uf : α → Fin 3 → ℝ} (hc : Measurable cf) (hu : Measurable uf) :
    Measurable fun a => bcG m F W θ b (cf a) (uf a) := by
  have hcj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have u0 : Measurable fun a => uf a 0 := (measurable_pi_apply 0).comp hu
  have u1 : Measurable fun a => uf a 1 := (measurable_pi_apply 1).comp hu
  have u2 : Measurable fun a => uf a 2 := (measurable_pi_apply 2).comp hu
  have a1 := bc_B_measurable_comp m F W θ b hc u1
  have a2 := hcj.comp (bc_B_measurable_comp m F W θ b hc (u1.add u0))
  have a3 := hcj.comp (bc_B_measurable_comp m F W θ b hc u2)
  have a4 := bc_B_measurable_comp m F W θ b hc (u2.add u0)
  unfold bcG
  exact ((a1.mul a2).mul a3).mul a4

/-! ### The forced words -/

/-- The forced block words at the Fib centre `k`: the pattern `e₀` for `u₂`, the digit `1` at
`k - L` for `u₀`, the empty word for `u₁`. -/
def bcForce (p : BcPar) (B k : ℕ) (i : Fin 3) (n : ℕ) : ℕ :=
  if i = 2 then (if k - B ≤ n ∧ n < k + B then p.e 0 ((n : ℤ) - k) else 0)
  else if i = 0 then (if n = k - p.L then 1 else 0) else 0

lemma bc_force_legal {m : ℕ} {p : BcPar} {B k : ℕ} (hp : BcOK m p (k - 1)) (hLB : p.L < B)
    (hk : B + 2 ≤ k) (i : Fin 3) : FibLegalOn (bcForce p B k i) (k - B) (k + B) := by
  have hf := hp.fin 0
  fin_cases i
  · refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_⟩ <;>
      simp only [bcForce, Fin.zero_eta, show (0 : Fin 3) ≠ 2 by decide, ite_false, ite_true]
    · split_ifs <;> omega
    · rintro ⟨h1, h2⟩; split_ifs at h1 h2 with ha hb <;> omega
    · rw [ite_eq_right (by omega)]
  · refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_⟩ <;>
      simp [bcForce, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide]
  · refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_⟩ <;>
      simp only [bcForce, Fin.reduceFinMk, ite_true]
    · split_ifs
      · exact hf.1 _
      · omega
    · rintro ⟨h1, h2⟩
      split_ifs at h1 h2 with ha hb
      · exact hf.2.1 ((n : ℤ) - k) ⟨h1, by
          rw [show ((n : ℤ) - k + 1) = ((n + 1 : ℕ) : ℤ) - k by push_cast; ring]; exact h2⟩
    · rw [ite_eq_right (by omega)]

lemma bc_force_blk2 {p : BcPar} {B k : ℕ} (hk : B + 2 ≤ k) {x : ℝ}
    (hx : fibCircWordOn (k - B) (k + B) x = bcForce p B k 2) :
    COst.costkBlk fibOneA (k - 1 - B) (k - 1 + B) (bcPat (k - 1) (p.e 0)) x := by
  intro j h1 h2
  have := congrFun hx (j + 1)
  unfold fibCircWordOn bcForce at this
  rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left (by omega),
    bc_fib_digit_succ] at this
  rw [this]; unfold bcPat; congr 1; push_cast; omega

lemma bc_force_blk0 {p : BcPar} {B k : ℕ} (hk : B + 2 ≤ k) (hL : p.L + 1 ≤ k) {x : ℝ}
    (hx : fibCircWordOn (k - B) (k + B) x = bcForce p B k 0) :
    COst.costkBlk fibOneA (k - 1 - B) (k - 1 + B) (COst.costkSingle (k - 1 - p.L) 1) x := by
  intro j h1 h2
  have := congrFun hx (j + 1)
  unfold fibCircWordOn bcForce at this
  rw [ite_eq_left (by omega), ite_eq_right (by decide), ite_eq_left rfl,
    bc_fib_digit_succ] at this
  rw [this]; unfold COst.costkSingle
  by_cases h : j = k - 1 - p.L
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

end GelfondSarnak.LocalLaws
