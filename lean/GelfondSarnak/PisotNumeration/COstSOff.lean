import GelfondSarnak.PisotNumeration.COstSRoot
import GelfondSarnak.PisotNumeration.CSmp3OffDom
import GelfondSarnak.PisotNumeration.CSmp3OffPoly

/-!
# Ostrowski sampling: test 4 (original offsets), domination and arc counts

Paper, proof of Proposition `c:ostrowski-sampling`: "Finally the weighted law of an
original-offset event, for fixed `x`, is at most twice its unweighted full-interval measure by
the reserve law, plus its small error.  Undoing the shift by `x` costs `O(N²/Y)` on every
event.  The offset discrepancy above therefore gives `O(|I|+N^{−5}+N²/Y) = O(|I|+Q^{−3})`."

* `costs_arc_count`: Weyl means `≤ E` through `H_n` bound the number of `n < L` with
  `{φ(A₀+n) − b} < ℓ` by `(ℓ/ρ+1) · 2L(2ρ + E + 1/(ρH_n))` (cover the arc by `⌊ℓ/ρ⌋+1` arcs
  of length `ρ` and use `csamp_count_small` on each);
* `costs_offset_dom`: the offset mass of `costsData` is at most twice the full-interval count
  divided by `Y`, plus `2⌊N²⌋/Y`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration

variable {a : ℕ → ℕ} {A : ℕ}

/-- The Weyl means of a shifted phase have the same size. -/
theorem costs_mean_shift (A₀ : ℤ) (L : ℕ) (φ : ℤ → ℝ) (k : ℤ) (c : ℝ) :
    ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) * (φ n - c)))‖ =
      ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) * φ n))‖ := by
  have h : intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) * (φ n - c))) =
      GelfondSarnak.e (-((k : ℝ) * c)) *
        intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) * φ n)) := by
    unfold intervalMean intervalSum
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only
    rw [show (k : ℝ) * (φ (A₀ + n) - c) = (k : ℝ) * φ (A₀ + n) + -((k : ℝ) * c) by ring,
      GelfondSarnak.e_add]
    ring
  rw [h, norm_mul, GelfondSarnak.norm_e, one_mul]

/-- Paper: c:ostrowski-sampling. Arc counts from Weyl means. -/
theorem costs_arc_count {L : ℕ} (hL : 0 < L) (A₀ : ℤ) (φ : ℤ → ℝ) {ρ E : ℝ} (hρ : 0 < ρ)
    (hρ4 : ρ ≤ 1 / 4) (Hn : ℕ) (hH : 1 ≤ Hn) (hE : 0 ≤ E)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) * φ n))‖ ≤ E)
    (b ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (((Finset.range L).filter (fun n : ℕ => Int.fract (φ (A₀ + n) - b) < ℓ)).card : ℝ) ≤
      (ℓ / ρ + 1) * (2 * L * (2 * ρ + E + 1 / (ρ * Hn))) := by
  classical
  set m : ℕ := ⌊ℓ / ρ⌋₊ + 1 with hm
  set c : ℕ → ℝ := fun i => b + ((i : ℝ) + 1 / 2) * ρ with hc
  set Bi : ℕ → Finset ℕ := fun i => (Finset.range L).filter (fun n : ℕ =>
    circleNorm ((fun z => φ z - c i) (A₀ + n)) < (2 * ρ) / 2) with hBi
  have hsub : (Finset.range L).filter (fun n : ℕ => Int.fract (φ (A₀ + n) - b) < ℓ) ⊆
      (Finset.range m).biUnion Bi := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnL, hlt⟩ := hn
    set t := Int.fract (φ (A₀ + n) - b) with ht
    have ht0 : 0 ≤ t := Int.fract_nonneg _
    set i : ℕ := ⌊t / ρ⌋₊ with hi
    rw [Finset.mem_biUnion]
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.mem_range, hm]
      have : i ≤ ⌊ℓ / ρ⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hlt.le hρ.le)
      omega
    · rw [hBi, Finset.mem_filter]
      refine ⟨hnL, ?_⟩
      have hi1 : (i : ℝ) ≤ t / ρ := Nat.floor_le (by positivity)
      have hi2 : t / ρ < (i : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hρ] at hi1
      rw [div_lt_iff₀ hρ] at hi2
      have heq : φ (A₀ + n) - c i = (t - ((i : ℝ) + 1 / 2) * ρ) +
          ((⌊φ (A₀ + n) - b⌋ : ℤ) : ℝ) := by
        rw [ht, Int.fract]; simp only [hc]; ring
      simp only
      rw [heq, circleNorm_add_int]
      refine lt_of_le_of_lt (costs_circleNorm_le_abs _) ?_
      rw [abs_lt]
      constructor <;> nlinarith
  have hone : ∀ i ∈ Finset.range m, ((Bi i).card : ℝ) ≤ 2 * L * (2 * ρ + E + 1 / (ρ * Hn)) := by
    intro i _
    have h := csamp_count_small hL A₀ (fun z => φ z - c i) (by positivity : (0 : ℝ) < 2 * ρ)
      (by linarith) Hn hH hE (fun k hk hkH => by
        rw [costs_mean_shift]; exact hmode k hk hkH)
    refine h.trans (le_of_eq ?_)
    rw [show 2 / (2 * ρ * Hn) = 1 / (ρ * Hn) by field_simp]
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm' : (m : ℝ) ≤ ℓ / ρ + 1 := by
    rw [hm]; push_cast
    have := Nat.floor_le (div_nonneg hℓ hρ.le)
    linarith
  exact mul_le_mul_of_nonneg_right hm' (by positivity)

/-- The offset `R_{gj}(z) − R_{gj_*}(z)` of the sampled data, as a polynomial. -/
def costsOffP {sh : COstLShape} (pp : COstSPoly sh) (j : Fin sh.nS) : Polynomial ℝ :=
  csmp3OffP sh.s pp.cf pp.Bp (pp.mm sh.g₀) (pp.jj j) (pp.jj sh.jstar) (pp.bsh (pp.jj j))
    (pp.bsh (pp.jj sh.jstar))

/-- Paper: c:ostrowski-sampling, test 4, domination step. -/
theorem costs_offset_dom {sh : COstLShape} (N : ℝ) (pp : COstSPoly sh)
    (Jg : Finset ℤ) (U : ℕ) {Y : ℝ} (hY : 0 < Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    (hwm : ∀ y ∈ Jg, cupRealMean U (w y) ≤ 2) (A₀ : ℤ) (L : ℕ)
    (hJ : ∀ y ∈ Jg, A₀ ≤ y ∧ y < A₀ + L) (j : Fin sh.nS) (b ℓ : ℝ) :
    costlOffsetMass a sh N (costsData a pp Jg U Y hY.le w hw) j b ℓ ≤
      2 * (((Finset.range L).filter (fun n : ℕ => Int.fract (alpha a *
        (costsOffP pp j).eval ((A₀ + n : ℤ) : ℝ) - b) < ℓ)).card : ℝ) / Y +
      2 * ⌊N ^ 2⌋₊ / Y := by
  classical
  set M := ⌊N ^ 2⌋₊ with hM
  set f : ℤ → ℝ := fun z => if Int.fract (alpha a * (costsOffP pp j).eval (z : ℝ) - b) < ℓ
    then 1 else 0 with hf
  have hf01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => by
    simp only [hf]; split_ifs <;> norm_num
  set G : ℤ → ℝ := fun y => cupRealMean M (fun x => f (y + x)) with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (hf01 _).1)
  -- step a: the offset mass is a data sum
  have ha : costlOffsetMass a sh N (costsData a pp Jg U Y hY.le w hw) j b ℓ =
      ∑ ι, (costsData a pp Jg U Y hY.le w hw).mass ι * (fun p : ℤ × ℕ => G p.1)
        (csmp2Atom Jg U ι).1 := by
    unfold costlOffsetMass
    refine Finset.sum_congr rfl fun ι _ => ?_
    congr 1
    simp only [hG, cupRealMean]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hf, costsData, costsDatum, csmp2PolyX_eval, costsOffP, csmp3OffP_eval]
    congr 3
    push_cast; ring_nf
  rw [ha, costsData_sum pp Jg U Y hY.le w hw (fun p => G p.1)]
  -- step b: the weights have mean at most two
  have hb : ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G (y, u.toNat).1) ≤
      ∑ y ∈ Jg, 2 * G y := by
    refine Finset.sum_le_sum fun y hy => ?_
    have : cupRealMean U (fun u => w y u * G (y, u.toNat).1) = cupRealMean U (w y) * G y := by
      unfold cupRealMean; rw [mul_assoc, Finset.sum_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (hwm y hy) (hG0 y)
  -- step c: enlarge `J_g` to the interval
  have hc : ∑ y ∈ Jg, G y ≤ ∑ n ∈ Finset.range L, G (A₀ + n) := by
    have hsub : Jg ⊆ (Finset.range L).image (fun n : ℕ => A₀ + n) := by
      intro y hy
      obtain ⟨h1, h2⟩ := hJ y hy
      rw [Finset.mem_image]
      refine ⟨(y - A₀).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hG0 y).trans (le_of_eq ?_)
    rw [Finset.sum_image fun a _ b _ h => by simpa using h]
  -- step d: translate the interval by `x`
  have hd : ∑ n ∈ Finset.range L, G (A₀ + n) ≤ ∑ n ∈ Finset.range L, f (A₀ + n) + M := by
    simp only [hG, cupRealMean]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hx : ∀ x ∈ Finset.Icc 1 M, ∑ n ∈ Finset.range L, f (A₀ + n + (x : ℕ)) ≤
        ∑ n ∈ Finset.range L, f (A₀ + n) + M := fun x hx => by
      refine (csmp3_shift_sum f (fun z => (hf01 z).1) (fun z => (hf01 z).2) A₀ L x).trans ?_
      have : (x : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hx).2
      linarith
    have hs0 : 0 ≤ ∑ n ∈ Finset.range L, f (A₀ + n) := Finset.sum_nonneg fun _ _ => (hf01 _).1
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0]; simp; linarith
    · have hM0 : (0 : ℝ) < M := by exact_mod_cast hpos
      calc (M : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 M, ∑ n ∈ Finset.range L, f (A₀ + n + (x : ℕ))
          ≤ (M : ℝ)⁻¹ * ∑ _x ∈ Finset.Icc 1 M, (∑ n ∈ Finset.range L, f (A₀ + n) + M) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hx) (by positivity)
        _ = _ := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            field_simp
            simp
  -- the count
  have hcount : ∑ n ∈ Finset.range L, f (A₀ + n) =
      (((Finset.range L).filter (fun n : ℕ => Int.fract (alpha a *
        (costsOffP pp j).eval ((A₀ + n : ℤ) : ℝ) - b) < ℓ)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hf]
    split_ifs <;> simp
  have hY' : 0 < Y⁻¹ := inv_pos.mpr hY
  calc Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G (y, u.toNat).1)
      ≤ Y⁻¹ * ∑ y ∈ Jg, 2 * G y := mul_le_mul_of_nonneg_left hb hY'.le
    _ = 2 * Y⁻¹ * ∑ y ∈ Jg, G y := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 * Y⁻¹ * (∑ n ∈ Finset.range L, f (A₀ + n) + M) :=
        mul_le_mul_of_nonneg_left (hc.trans hd) (by positivity)
    _ = _ := by rw [hcount]; ring

end GelfondSarnak.PisotNumeration.COst
