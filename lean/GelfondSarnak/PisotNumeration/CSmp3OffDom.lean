import GelfondSarnak.PisotNumeration.CSmp3OffLaw
import GelfondSarnak.PisotNumeration.CSmp3OffPoly
import GelfondSarnak.PisotNumeration.CSmp2Data

/-!
# Domination of the original offsets by the uniform law

Paper, proof of Proposition `c:arithmetic-sampling`, the original offsets: "For an original
offset and a fixed `x`, `c:reserved-row-law` dominates the measure of every event by twice its
unweighted measure over the full `y` interval, up to `O(N^{−20K_0})`. Translating that interval
by `x` changes this bound by `O(N^2/Y)`, independently of the event."

For the data measure `csmp2Data` (atoms `(y, u) ∈ J_g × [1, U]`, masses `w(y,u)/(YU)`), if
`𝔼_u w(y, u) ≤ 2` for `y ∈ J_g` (the reserved-row law with `a = 0`) and `J_g ⊆ [A₀, A₀ + L)`,
`L ≤ Y`, then the offset mass of every measurable event is at most
`2ν(S) + 2⌊N²⌋/Y`, where `ν` is the uniform law of the offset `α_*(R_{gj}(z) − R_{gj_*}(z))`,
`z ∈ [A₀, A₀ + L)` (`csmp3_offset_dom`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The offset `R_{gj}(z) − R_{gj_*}(z)`, `R_{gj}(z) = P(m_g z + j) + b_j`. -/
def csmp3OffF {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (j : Fin sh.nS) (z : ℝ) : ℝ :=
  (csmp2PolyR sh.s pp.a pp.Bp ((pp.mm sh.g₀ : ℝ) * z + pp.jj j) + pp.bsh (pp.jj j)) -
    (csmp2PolyR sh.s pp.a pp.Bp ((pp.mm sh.g₀ : ℝ) * z + pp.jj sh.jstar) +
      pp.bsh (pp.jj sh.jstar))

/-- The uniform law of the offset on `[A₀, A₀ + L)`. -/
def csmp3OffLaw (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (pp : CSmp2Poly sh)
    (j : Fin sh.nS) (A₀ : ℤ) (L : ℕ) : Measure (UnitAddTorus (Fin (dimP β))) :=
  csmp3Unif L (fun n => ctorProj (csampPt β (c : ℝ) (csampRstar β ε N)
    (csmp3OffF pp j ((A₀ + n : ℤ) : ℝ))))

/-- Shifting an interval sum of a `[0,1]`-valued function by `x`. -/
theorem csmp3_shift_sum (f : ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) (A₀ : ℤ)
    (L x : ℕ) :
    ∑ n ∈ Finset.range L, f (A₀ + n + x) ≤ ∑ n ∈ Finset.range L, f (A₀ + n) + x := by
  have h1 := Finset.sum_range_add (fun n : ℕ => f (A₀ + n)) x L
  have h2 := Finset.sum_range_add (fun n : ℕ => f (A₀ + n)) L x
  rw [add_comm x L] at h1
  have h3 : ∑ k ∈ Finset.range L, f (A₀ + ((x + k : ℕ) : ℤ)) =
      ∑ n ∈ Finset.range L, f (A₀ + n + x) :=
    Finset.sum_congr rfl fun n _ => by congr 1; push_cast; ring
  have h4 : 0 ≤ ∑ k ∈ Finset.range x, f (A₀ + ((k : ℕ) : ℤ)) :=
    Finset.sum_nonneg fun _ _ => hf0 _
  have h5 : ∑ k ∈ Finset.range x, f (A₀ + ((L + k : ℕ) : ℤ)) ≤ x := by
    calc _ ≤ ∑ _k ∈ Finset.range x, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hf1 _
      _ = x := by simp
  linarith

/-- Paper: c:arithmetic-sampling, test 4 (original offsets), domination step. -/
theorem csmp3_offset_dom (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (pp : CSmp2Poly sh)
    (Jg : Finset ℤ) (U : ℕ) {Y : ℝ} (hY : 0 < Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    (hwm : ∀ y ∈ Jg, cupRealMean U (w y) ≤ 2) (A₀ : ℤ) (L : ℕ) (hLY : (L : ℝ) ≤ Y)
    (hJ : ∀ y ∈ Jg, A₀ ≤ y ∧ y < A₀ + L) (j : Fin sh.nS)
    (S : Set (UnitAddTorus (Fin (dimP β)))) (hS : MeasurableSet S) :
    csampOffsetMass c sh ε N (csmp2Data pp Jg U Y hY.le w hw) j S ≤
      2 * (csmp3OffLaw c ε N pp j A₀ L S).toReal + 2 * ⌊N ^ 2⌋₊ / Y := by
  set M := ⌊N ^ 2⌋₊ with hM
  set f : ℤ → ℝ := fun z => S.indicator 1 (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N)
    (csmp3OffF pp j (z : ℝ)))) with hf
  have hf01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => csmp3_indicator_le S _
  set G : ℤ → ℝ := fun y => cupRealMean M (fun x => f (y + x)) with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (hf01 _).1)
  -- step a: the offset mass is a data sum
  have ha : csampOffsetMass c sh ε N (csmp2Data pp Jg U Y hY.le w hw) j S =
      ∑ ι, (csmp2Data pp Jg U Y hY.le w hw).mass ι * (fun p : ℤ × ℕ => G p.1)
        (csmp2Atom Jg U ι).1 := by
    unfold csampOffsetMass
    refine Finset.sum_congr rfl fun ι _ => ?_
    congr 1
    simp only [hG, cupRealMean]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hf, csmp2Data, csmp2Datum, csmp2PolyX_eval, csmp3OffF]
    congr 4 <;> push_cast <;> ring_nf
  rw [ha, csmp2Data_sum pp Jg U Y hY.le w hw (fun p => G p.1)]
  -- step b: the weights have mean at most two
  have hb : ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G y) ≤ ∑ y ∈ Jg, 2 * G y := by
    refine Finset.sum_le_sum fun y hy => ?_
    have : cupRealMean U (fun u => w y u * G y) = cupRealMean U (w y) * G y := by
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
  -- the law
  have hν : (L : ℝ) * (csmp3OffLaw c ε N pp j A₀ L S).toReal =
      ∑ n ∈ Finset.range L, f (A₀ + n) := by
    unfold csmp3OffLaw
    rw [csmp3Unif_apply L _ hS]
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · subst h0; simp
    · have hL0 : (0 : ℝ) < L := by exact_mod_cast hpos
      field_simp
      rfl
  have hν0 : 0 ≤ (csmp3OffLaw c ε N pp j A₀ L S).toReal := ENNReal.toReal_nonneg
  have hY' : 0 < Y⁻¹ := inv_pos.mpr hY
  calc Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G (y, u.toNat).1)
      ≤ Y⁻¹ * ∑ y ∈ Jg, 2 * G y := mul_le_mul_of_nonneg_left hb hY'.le
    _ = 2 * Y⁻¹ * ∑ y ∈ Jg, G y := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 * Y⁻¹ * ((L : ℝ) * (csmp3OffLaw c ε N pp j A₀ L S).toReal + M) := by
        rw [hν]; exact mul_le_mul_of_nonneg_left (hc.trans hd) (by positivity)
    _ = 2 * ((L : ℝ) / Y) * (csmp3OffLaw c ε N pp j A₀ L S).toReal + 2 * M / Y := by
        field_simp
    _ ≤ 2 * 1 * (csmp3OffLaw c ε N pp j A₀ L S).toReal + 2 * M / Y := by
        gcongr
        rw [div_le_one hY]; exact hLY
    _ = _ := by ring

end GelfondSarnak.PisotNumeration
