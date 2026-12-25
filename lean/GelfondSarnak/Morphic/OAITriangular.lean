import GelfondSarnak.Morphic.OAIDensity
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Triangular arithmetic saving: the core of OAI Lemma 13.7

OAI, Lemma 13.7 (Triangular arithmetic saving), proof: "Fix the nonselected variables. ... Sum
the selected variables in the order `q_k, q_{k−1}, …, q_1`. When summing `q_j`, every remaining
earlier test is independent of it, and its own test has one of the preceding uniform bounds. ...
Backward induction therefore gives a factor `(O(B log B)/P₀)^k`."

Abstract form (`sum_triangular_le`): prime variables are the coordinates of `f : ι → ℕ`, each
ranging over a finite set `P` with weights `w ≥ 0`. Test `j < k` uses the selected coordinate
`sel j`, the earlier selected coordinates and the nonselected ones; for every value of the other
coordinates its weighted sum over `f (sel j) ∈ P` is at most `β`. Then
`∑_f ∏_i w(f i) ∏_{j<k} 1_{T_j}(f) ≤ (∑_P w)^{|ι|−k} β^k`.

The two uniform test bounds of the lemma, for the weights `1/q` on `S`:
* `sum_inv_test_dvd_le` (type 1, `q ∣ D_j`, `D_j ≠ 0`): `≤ log|D_j|/(B^{1−ε} P₀)`;
* `sum_inv_test_progression_le` (type 2, `a_j q + c_j ≡ 0 mod r_j`, `a_j ≢ 0`): `≤ (2 + B)/P₀`
  ("invertibility leaves one residue class modulo `r_j`. Comparison with ... `1/x` along that
  progression gives ... `≤ (1 + B)/P₀`"; we use the harmonic bound `H_N ≤ 1 + log N`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

section Triangular

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator of a test as a real number. -/
def tInd (T : Prop) : ℝ := if T then 1 else 0

theorem tInd_nonneg (T : Prop) : 0 ≤ tInd T := by unfold tInd; split_ifs <;> norm_num

theorem tInd_le_one (T : Prop) : tInd T ≤ 1 := by unfold tInd; split_ifs <;> norm_num

theorem tInd_congr {T T' : Prop} (h : T ↔ T') : tInd T = tInd T' := by
  unfold tInd; simp only [h]

/-- Exchange of one coordinate with an extra summation variable. -/
theorem sum_piFinset_swap (P : Finset ℕ) (i : ι) (Φ : (ι → ℕ) → ℕ → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : ι => P), ∑ q ∈ P, Φ f q =
      ∑ f ∈ Fintype.piFinset (fun _ : ι => P), ∑ q ∈ P,
        Φ (Function.update f i q) (f i) := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun fq => (Function.update fq.1 i fq.2, fq.1 i))
    (fun fq => (Function.update fq.1 i fq.2, fq.1 i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨f, q⟩ h
    simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun a => ?_, h.1 i⟩
    by_cases ha : a = i
    · subst ha; simp [h.2]
    · simp [ha, h.1 a]
  · rintro ⟨f, q⟩ h
    simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun a => ?_, h.1 i⟩
    by_cases ha : a = i
    · subst ha; simp [h.2]
    · simp [ha, h.1 a]
  · rintro ⟨f, q⟩ _
    simp
  · rintro ⟨f, q⟩ _
    simp
  · rintro ⟨f, q⟩ _
    simp

/-- One step of the backward elimination. -/
theorem sum_coord_test_le (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (i : ι)
    (Ψ : (ι → ℕ) → ℝ) (hΨ : ∀ f, 0 ≤ Ψ f) (hΨi : ∀ f q, Ψ (Function.update f i q) = Ψ f)
    (t : (ι → ℕ) → ℝ) (β : ℝ)
    (hβ : ∀ f ∈ Fintype.piFinset (fun _ : ι => P), ∑ q ∈ P, w q * t (Function.update f i q) ≤ β) :
    (∑ q ∈ P, w q) * ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ f * w (f i) * t f ≤
      β * ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ f * w (f i) := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [sum_piFinset_swap P i (fun f q => w q * (Ψ f * w (f i) * t f))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  have hfi : f i ∈ P := Fintype.mem_piFinset.1 hf i
  have : ∑ q ∈ P, w (f i) * (Ψ (Function.update f i q) *
      w (Function.update f i q i) * t (Function.update f i q)) =
      Ψ f * w (f i) * ∑ q ∈ P, w q * t (Function.update f i q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hΨi]; simp only [Function.update_self]; ring
  rw [this]
  calc Ψ f * w (f i) * ∑ q ∈ P, w q * t (Function.update f i q) ≤ Ψ f * w (f i) * β :=
        mul_le_mul_of_nonneg_left (hβ f hf) (mul_nonneg (hΨ f) (hw _ hfi))
    _ = β * (Ψ f * w (f i)) := by ring

/-- OAI Lemma 13.7, abstract core: backward elimination of `k` triangular tests. -/
theorem sum_triangular_le (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hv : 0 < ∑ p ∈ P, w p) (sel : ℕ → ι) (T : ℕ → (ι → ℕ) → Prop) (β : ℝ) :
    ∀ k : ℕ, Set.InjOn sel (Set.Iio k) →
      (∀ j < k, ∀ f g : ι → ℕ, (∀ i, (∀ l < k, sel l = i → l ≤ j) → f i = g i) →
        (T j f ↔ T j g)) →
      (∀ j < k, ∀ f ∈ Fintype.piFinset (fun _ : ι => P),
        ∑ q ∈ P, w q * tInd (T j (Function.update f (sel j) q)) ≤ β) →
      ∑ f ∈ Fintype.piFinset (fun _ : ι => P),
          (∏ i, w (f i)) * ∏ j ∈ Finset.range k, tInd (T j f) ≤
        (∑ p ∈ P, w p) ^ (Fintype.card ι - k) * β ^ k := by
  intro k
  induction k with
  | zero =>
    intro _ _ _
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.sub_zero, pow_zero]
    rw [← Finset.prod_univ_sum (fun _ : ι => P) (fun _ p => w p), Finset.prod_const,
      Finset.card_univ]
  | succ k ih =>
    intro hinj hdep hT
    set i := sel k with hi
    set v := ∑ p ∈ P, w p
    -- the earlier tests do not depend on the coordinate `sel k`
    have hdepk : ∀ j < k, ∀ f q, (T j (Function.update f i q) ↔ T j f) := by
      intro j hj f q
      refine hdep j (by omega) _ _ fun i' hi' => ?_
      have hne : i' ≠ i := by
        rintro rfl
        have := hi' k (by omega) rfl
        omega
      simp [hne]
    have ih' := ih (hinj.mono fun x hx => by simp only [Set.mem_Iio] at hx ⊢; omega)
      (fun j hj f g hfg => hdep j (by omega) f g fun i' hi' => hfg i' fun l hl => hi' l (by omega))
      (fun j hj f hf => hT j (by omega) f hf)
    obtain ⟨p₀, hp₀⟩ : P.Nonempty := by
      by_contra hP
      rw [Finset.not_nonempty_iff_eq_empty] at hP
      have : v = 0 := by simp only [v, hP, Finset.sum_empty]
      rw [this] at hv
      exact lt_irrefl _ hv
    have hβ0 : 0 ≤ β := le_trans (Finset.sum_nonneg fun q hq =>
      mul_nonneg (hw q hq) (tInd_nonneg _))
      (hT k (by omega) (fun _ => p₀) (Fintype.mem_piFinset.2 fun _ => hp₀))
    -- `k + 1 ≤ |ι|`
    have hcard : k + 1 ≤ Fintype.card ι := by
      have := Finset.card_le_card_of_injOn sel (s := Finset.range (k + 1)) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
        (fun a ha b hb hab => hinj (by simpa using ha) (by simpa using hb) hab)
      simpa using this
    set Ψ : (ι → ℕ) → ℝ := fun f =>
      (∏ i' ∈ Finset.univ.erase i, w (f i')) * ∏ j ∈ Finset.range k, tInd (T j f) with hΨ
    have hprod : ∀ f : ι → ℕ, ∏ i', w (f i') = (∏ i' ∈ Finset.univ.erase i, w (f i')) * w (f i) :=
      fun f => (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    have hLk : ∀ f : ι → ℕ, (∏ i', w (f i')) * ∏ j ∈ Finset.range k, tInd (T j f) = Ψ f * w (f i) :=
      fun f => by rw [hprod, hΨ]; ring
    have hLk1 : ∀ f : ι → ℕ, (∏ i', w (f i')) * ∏ j ∈ Finset.range (k + 1), tInd (T j f) =
        Ψ f * w (f i) * tInd (T k f) := fun f => by
      rw [Finset.prod_range_succ, ← mul_assoc, hLk]
    have hΨi : ∀ f q, Ψ (Function.update f i q) = Ψ f := by
      intro f q
      simp only [hΨ]
      congr 1
      · refine Finset.prod_congr rfl fun i' hi' => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
      · refine Finset.prod_congr rfl fun j hj => tInd_congr (hdepk j (Finset.mem_range.1 hj) f q)
    have hΨ0 : ∀ f ∈ Fintype.piFinset (fun _ : ι => P), 0 ≤ Ψ f := by
      intro f hf
      exact mul_nonneg (Finset.prod_nonneg fun i' _ => hw _ (Fintype.mem_piFinset.1 hf i'))
        (Finset.prod_nonneg fun j _ => tInd_nonneg _)
    -- one elimination step (with `Ψ` replaced by its nonnegative part off `piFinset`)
    set Ψ' : (ι → ℕ) → ℝ := fun f => max (Ψ f) 0
    have hΨ'eq : ∀ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ' f = Ψ f :=
      fun f hf => max_eq_left (hΨ0 f hf)
    have hstep := sum_coord_test_le P w hw i Ψ' (fun f => le_max_right _ _)
      (fun f q => by simp only [Ψ', hΨi]) (fun f => tInd (T k f)) β (fun f hf => hT k (by omega) f hf)
    have e1 : ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ' f * w (f i) * tInd (T k f) =
        ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ f * w (f i) * tInd (T k f) :=
      Finset.sum_congr rfl fun f hf => by rw [hΨ'eq f hf]
    have e2 : ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ' f * w (f i) =
        ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ f * w (f i) :=
      Finset.sum_congr rfl fun f hf => by rw [hΨ'eq f hf]
    rw [e1, e2] at hstep
    rw [Finset.sum_congr rfl fun f _ => hLk1 f]
    rw [Finset.sum_congr rfl fun f _ => hLk f] at ih'
    have h1 : v * ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ f * w (f i) * tInd (T k f) ≤
        v * (v ^ (Fintype.card ι - (k + 1)) * β ^ (k + 1)) := by
      refine hstep.trans ?_
      have hpow : v ^ (Fintype.card ι - k) = v * v ^ (Fintype.card ι - (k + 1)) := by
        rw [← pow_succ']; congr 1; omega
      calc β * ∑ f ∈ Fintype.piFinset (fun _ : ι => P), Ψ f * w (f i)
          ≤ β * (v ^ (Fintype.card ι - k) * β ^ k) := mul_le_mul_of_nonneg_left ih' hβ0
        _ = v * (v ^ (Fintype.card ι - (k + 1)) * β ^ (k + 1)) := by rw [hpow]; ring
    exact le_of_mul_le_mul_left h1 hv

end Triangular

/-! ### The two uniform test bounds -/

theorem lt_of_mem_bandSet_exp {B : ℝ} {p : ℕ} (hp : p ∈ bandSet B) : p ≤ ⌊Real.exp B⌋₊ := by
  rcases Finset.mem_union.1 hp with h | h
  · have := (Finset.mem_filter.1 h).1; rw [Finset.mem_range] at this; omega
  · have := (Finset.mem_filter.1 h).1; rw [Finset.mem_range] at this; omega

theorem oaiP0_lt_of_mem_bandSet' {B : ℝ} (hB : 1 ≤ B) {p : ℕ} (hp : p ∈ bandSet B) :
    oaiP0 B < p := by
  have hlog : B ^ (1 - oaiEps) < Real.log p ∧ p.Prime := by
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨-, hpr, h1, -⟩ := Finset.mem_filter.mp h
      refine ⟨lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hB ?_) h1, hpr⟩
      unfold oaiEta oaiEps; norm_num
    · obtain ⟨-, hpr, h1, -⟩ := Finset.mem_filter.mp h
      exact ⟨h1, hpr⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hlog.2.pos
  unfold oaiP0
  calc Real.exp (B ^ (1 - oaiEps)) < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hlog.1
    _ = p := Real.exp_log hp0

/-- Type 1 test bound: `∑_{q∈S} q⁻¹ 1_{Z ≠ 0, q ∣ Z} ≤ M/(B^{1−ε} P₀)` when `log|Z| ≤ M`. -/
theorem sum_inv_test_dvd_le {B : ℝ} (hB : 1 ≤ B) (Z : ℤ) {M : ℝ} (hM : 0 ≤ M)
    (hZM : Z ≠ 0 → Real.log |(Z : ℝ)| ≤ M) :
    ∑ q ∈ bandSet B, (q : ℝ)⁻¹ * tInd (Z ≠ 0 ∧ (q : ℤ) ∣ Z) ≤
      M / (B ^ (1 - oaiEps) * oaiP0 B) := by
  have hden : 0 < B ^ (1 - oaiEps) * oaiP0 B :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  by_cases hZ : Z = 0
  · simp only [hZ, ne_eq, not_true_eq_false, false_and, tInd, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]
    exact div_nonneg hM hden.le
  · have : ∑ q ∈ bandSet B, (q : ℝ)⁻¹ * tInd (Z ≠ 0 ∧ (q : ℤ) ∣ Z) =
        ∑ q ∈ (bandSet B).filter (fun q : ℕ => (q : ℤ) ∣ Z), (q : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [tInd, hZ, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp
    rw [this]
    exact (sum_inv_bandSet_dvd_le hB hZ).trans (div_le_div_of_nonneg_right (hZM hZ) hden.le)

/-- Harmonic sum over one residue class: `∑_{q∈S, q ≡ s (r)} 1/q ≤ (2 + B)/P₀` for `r ∈ S`. -/
theorem sum_inv_bandSet_mod_le {B : ℝ} (hB : 1 ≤ B) {r : ℕ} (hr : r ∈ bandSet B) (s : ℕ) :
    ∑ q ∈ (bandSet B).filter (fun q => q % r = s), (q : ℝ)⁻¹ ≤ (2 + B) / oaiP0 B := by
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have hP0r : oaiP0 B < r := oaiP0_lt_of_mem_bandSet' hB hr
  have hr0 : 0 < r := (bandSet_prime hr).pos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  set N := ⌊Real.exp B⌋₊ / r with hN
  set g : ℕ → ℝ := fun m => if m = 0 then (oaiP0 B)⁻¹ else ((m : ℝ) * r)⁻¹ with hg
  set U := (bandSet B).filter (fun q => q % r = s) with hU
  have hterm : ∀ q ∈ U, (q : ℝ)⁻¹ ≤ g (q / r) := by
    intro q hq
    have hqS := (Finset.mem_filter.1 hq).1
    have hqP := oaiP0_lt_of_mem_bandSet' hB hqS
    have hq0 : (0 : ℝ) < q := lt_trans hP0 hqP
    simp only [hg]
    split_ifs with h0
    · exact inv_anti₀ hP0 hqP.le
    · have h1 : (q / r : ℕ) * r ≤ q := Nat.div_mul_le_self q r
      have h1' : ((q / r : ℕ) : ℝ) * r ≤ q := by exact_mod_cast h1
      have hpos : (0 : ℝ) < ((q / r : ℕ) : ℝ) * r :=
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hrR
      exact inv_anti₀ hpos h1'
  have hinj : Set.InjOn (fun q => q / r) (U : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    simp only at hab
    rw [← Nat.div_add_mod a r, ← Nat.div_add_mod b r, hab, ha', hb']
  have himg : U.image (fun q => q / r) ⊆ Finset.range (N + 1) := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_range, Nat.lt_succ_iff, hN]
    exact Nat.div_le_div_right (lt_of_mem_bandSet_exp (Finset.mem_filter.1 hq).1)
  have hg0 : ∀ m, 0 ≤ g m := fun m => by
    simp only [hg]; split_ifs
    · exact inv_nonneg.2 hP0.le
    · positivity
  calc ∑ q ∈ U, (q : ℝ)⁻¹ ≤ ∑ q ∈ U, g (q / r) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ U.image (fun q => q / r), g m := (Finset.sum_image hinj).symm
    _ ≤ ∑ m ∈ Finset.range (N + 1), g m :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun m _ _ => hg0 m
    _ = (oaiP0 B)⁻¹ + (r : ℝ)⁻¹ * (harmonic N : ℝ) := by
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        unfold harmonic
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [hg, Nat.succ_ne_zero, ↓reduceIte]
        push_cast
        rw [mul_inv, mul_comm]
    _ ≤ (oaiP0 B)⁻¹ + (oaiP0 B)⁻¹ * (1 + B) := by
        have hH0 : (0 : ℝ) ≤ (harmonic N : ℝ) := by unfold harmonic; push_cast; positivity
        refine add_le_add le_rfl (mul_le_mul (inv_anti₀ hP0 hP0r.le) ?_ hH0
          (inv_nonneg.2 hP0.le))
        · refine (harmonic_le_one_add_log N).trans ?_
          gcongr
          rcases Nat.eq_zero_or_pos N with h0 | hNpos
          · rw [h0]; simp; linarith
          · have hNle : (N : ℝ) ≤ Real.exp B := by
              have h1 : N ≤ ⌊Real.exp B⌋₊ := Nat.div_le_self _ _
              exact (Nat.cast_le.2 h1).trans (Nat.floor_le (Real.exp_pos B).le)
            calc Real.log N ≤ Real.log (Real.exp B) :=
                  Real.log_le_log (by exact_mod_cast hNpos) hNle
              _ = B := Real.log_exp B
    _ = (2 + B) / oaiP0 B := by field_simp; ring

/-- Type 2 test bound: `∑_{q∈S} q⁻¹ 1_{r ∤ a, r ∣ a q + c} ≤ (2 + B)/P₀` for `r ∈ S`. -/
theorem sum_inv_test_progression_le {B : ℝ} (hB : 1 ≤ B) (a c : ℤ) {r : ℕ}
    (hr : r ∈ bandSet B) :
    ∑ q ∈ bandSet B, (q : ℝ)⁻¹ * tInd (¬ (r : ℤ) ∣ a ∧ (r : ℤ) ∣ a * q + c) ≤
      (2 + B) / oaiP0 B := by
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have hrp := bandSet_prime hr
  have hrP : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hrp
  by_cases ha : (r : ℤ) ∣ a
  · simp only [ha, not_true_eq_false, false_and, tInd, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]
    positivity
  · by_cases hex : ∃ q₁ ∈ bandSet B, (r : ℤ) ∣ a * q₁ + c
    · obtain ⟨q₁, -, hq₁⟩ := hex
      have hsub : ∀ q ∈ bandSet B, (r : ℤ) ∣ a * q + c → q % r = q₁ % r := by
        intro q _ hq
        have h1 : (r : ℤ) ∣ a * ((q : ℤ) - q₁) := by
          have := dvd_sub hq hq₁
          rwa [show a * (q : ℤ) + c - (a * q₁ + c) = a * ((q : ℤ) - q₁) by ring] at this
        rcases hrP.dvd_or_dvd h1 with h2 | h2
        · exact absurd h2 ha
        · exact (Nat.modEq_iff_dvd.2 h2).symm
      have heq : ∑ q ∈ bandSet B, (q : ℝ)⁻¹ * tInd (¬ (r : ℤ) ∣ a ∧ (r : ℤ) ∣ a * q + c) ≤
          ∑ q ∈ (bandSet B).filter (fun q => q % r = q₁ % r), (q : ℝ)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun q hq => ?_
        unfold tInd
        split_ifs with h1 h2 h2
        · simp
        · exact absurd (hsub q hq h1.2) h2
        · simp only [mul_zero]; positivity
        · simp
      exact heq.trans (sum_inv_bandSet_mod_le hB hr _)
    · push Not at hex
      rw [Finset.sum_eq_zero fun q hq => by
        simp only [tInd, hex q hq, and_false, ↓reduceIte, mul_zero]]
      positivity

end

end GelfondSarnak.Morphic
