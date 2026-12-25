import GelfondSarnak.Morphic.ExtensionShortSplit
import GelfondSarnak.Morphic.RationalFreq

/-!
# Short means near height functions on the windows: residue expansion and prime-power reduction

Paper, proof of Lemma d:height-projection: "The second assertion of Lemma d:short-projected
says that the distance of the unprojected mean `L_{H,0}(bA)` to `𝓗₀` tends to zero. The same
holds for `b(n) = e(−an/q)` by its finite multiplicative decomposition, at each fixed `q`", and
the bounded reduction of the proof of Theorem d:weight-spectrum:
"`u_j(n) = u'_j(n) ∏_{p∣n} c_{j,p}`, truncating to `p ≤ R` has mean error at most
`C ∑_{p>R}(c_{j,p} − 1)/p ≤ C(C − 1)/R` […] These are bounded periodic multipliers".

`WindowShortHeight` follows from the second assertion of Lemma d:short-projected on the windows for
the one-bounded reduced weight and every character-like periodic multiplier, with a constant uniform
in the multiplier (`CharWindowSqrt.lean`), and from the `LambertDigits` residue expansion: the periodic multiplier `e(−kn/m) ∏_{p≤R, p∣n} c_p` is expanded into residue classes
and these into the `LambertDigits` dilation components, the error of the truncation is small in
mean, and the deviations of linear combinations are controlled by Cauchy–Schwarz.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped ComplexConjugate NNReal

/-! ### Window deviations -/

/-- The window mean square of `H⁻¹ ∑_{h<H} F(n+h) − n^{it} φ(n/N)` over `n ∈ W`. -/
def heightDev (N : ℕ) (W : Finset ℕ) (t : ℝ) (F : ℕ → ℂ) (H : ℕ) (φ : ℝ → ℂ) : ℝ :=
  ((W.card : ℝ))⁻¹ * ∑ n ∈ W, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, F (n + h) -
    Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) * φ ((n : ℝ) / N)‖ ^ 2

/-- The short means of `F` along the windows are within `K/log H` of admissible height functions,
for every `H ≥ 2`. -/
def ShortHeightGood (N : ℕ → ℕ) (W : ℕ → Finset ℕ) (t : ℕ → ℝ) (F : ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ H : ℕ, 2 ≤ H → ∀ η : ℝ, 0 < η → ∃ φ : ℝ → ℂ, AdmissibleHeight φ ∧
    ∀ᶠ j in atTop, heightDev (N j) (W j) (t j) F H φ ≤ K / Real.log H + η

/-! ### Admissible height functions form a vector space -/

theorem admissibleHeight_zero : AdmissibleHeight (fun _ => (0 : ℂ)) :=
  ⟨⟨0, LipschitzWith.const 0⟩, ⟨0, fun _ => by simp⟩, 1, one_pos, fun _ _ => rfl⟩

theorem AdmissibleHeight.add {φ ψ : ℝ → ℂ} (hφ : AdmissibleHeight φ) (hψ : AdmissibleHeight ψ) :
    AdmissibleHeight (fun x => φ x + ψ x) := by
  obtain ⟨⟨K, hK⟩, ⟨C, hC⟩, δ, hδ, h0⟩ := hφ
  obtain ⟨⟨K', hK'⟩, ⟨C', hC'⟩, δ', hδ', h0'⟩ := hψ
  refine ⟨⟨K + K', hK.add hK'⟩, ⟨C + C', fun x => (norm_add_le _ _).trans
    (add_le_add (hC x) (hC' x))⟩, min δ δ', lt_min hδ hδ', fun x hx => ?_⟩
  show φ x + ψ x = 0
  rw [h0 x (hx.trans (min_le_left _ _)), h0' x (hx.trans (min_le_right _ _)), add_zero]

theorem AdmissibleHeight.const_mul {φ : ℝ → ℂ} (hφ : AdmissibleHeight φ) (w : ℂ) :
    AdmissibleHeight (fun x => w * φ x) := by
  obtain ⟨⟨K, hK⟩, ⟨C, hC⟩, δ, hδ, h0⟩ := hφ
  refine ⟨⟨‖w‖₊ * K, (lipschitzWith_smul w).comp hK⟩, ⟨‖w‖ * C, fun x => ?_⟩, δ, hδ,
    fun x hx => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  · show w * φ x = 0
    rw [h0 x hx, mul_zero]

theorem admissibleHeight_sum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (φ : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, AdmissibleHeight (φ i)) :
    AdmissibleHeight (fun x => ∑ i ∈ s, w i * φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using admissibleHeight_zero
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((h a (Finset.mem_insert_self a s)).const_mul (w a)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Linear combinations -/

theorem sq_sum_le_weighted {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = w i * x i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 = w i * x i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  exact h

/-- The deviation of a linear combination, by Cauchy–Schwarz. -/
theorem heightDev_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) (F : ℕ → ℂ) (G : ι → ℕ → ℂ)
    (φ : ι → ℝ → ℂ) {N : ℕ} {W : Finset ℕ} (hW : ∀ n ∈ W, 1 ≤ n)
    (hF : ∀ n, 1 ≤ n → F n = ∑ i ∈ s, w i * G i n) (t : ℝ) (H : ℕ) :
    heightDev N W t F H (fun x => ∑ i ∈ s, w i * φ i x) ≤
      (∑ i ∈ s, ‖w i‖) * ∑ i ∈ s, ‖w i‖ * heightDev N W t (G i) H (φ i) := by
  set Z : ℕ → ℂ := fun n => Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) with hZ
  set X : ι → ℕ → ℂ := fun i n =>
    (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, G i (n + h) - Z n * φ i ((n : ℝ) / N) with hX
  have hpt : ∀ n ∈ W, (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, F (n + h) -
      Z n * ∑ i ∈ s, w i * φ i ((n : ℝ) / N) = ∑ i ∈ s, w i * X i n := by
    intro n hn
    have hF' : ∀ h ∈ Finset.range H, F (n + h) = ∑ i ∈ s, w i * G i (n + h) :=
      fun h _ => hF _ (by have := hW n hn; omega)
    have e : ∑ i ∈ s, w i * X i n = (H : ℂ)⁻¹ * ∑ i ∈ s, ∑ h ∈ Finset.range H, w i * G i (n + h) -
        Z n * ∑ i ∈ s, w i * φ i ((n : ℝ) / N) := by
      simp only [hX, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, Finset.sum_congr rfl hF', Finset.sum_comm]
  unfold heightDev
  set S := ∑ i ∈ s, ‖w i‖ with hS
  calc ((W.card : ℝ))⁻¹ * ∑ n ∈ W, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, F (n + h) -
        Z n * (fun x => ∑ i ∈ s, w i * φ i x) ((n : ℝ) / N)‖ ^ 2
      ≤ ((W.card : ℝ))⁻¹ * ∑ n ∈ W, S * ∑ i ∈ s, ‖w i‖ * ‖X i n‖ ^ 2 := by
        gcongr with n hn
        rw [hpt n hn]
        calc ‖∑ i ∈ s, w i * X i n‖ ^ 2 ≤ (∑ i ∈ s, ‖w i‖ * ‖X i n‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans
                (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
          _ ≤ _ := sq_sum_le_weighted s _ _ fun i _ => norm_nonneg _
    _ = S * ∑ i ∈ s, ‖w i‖ * (((W.card : ℝ))⁻¹ * ∑ n ∈ W, ‖X i n‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => by ring

/-- Good multipliers are closed under finite linear combinations. -/
theorem ShortHeightGood.sum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (F : ℕ → ℂ)
    (G : ι → ℕ → ℂ) {N : ℕ → ℕ} {W : ℕ → Finset ℕ} {t : ℕ → ℝ} (hW : ∀ j, ∀ n ∈ W j, 1 ≤ n)
    (hF : ∀ n, 1 ≤ n → F n = ∑ i ∈ s, w i * G i n) (K : ι → ℝ)
    (hG : ∀ i ∈ s, ShortHeightGood N W t (G i) (K i)) :
    ShortHeightGood N W t F ((∑ i ∈ s, ‖w i‖) * ∑ i ∈ s, ‖w i‖ * K i) := by
  classical
  intro H hH η hη
  set S := ∑ i ∈ s, ‖w i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  set η' := η / (S ^ 2 + 1) with hη'
  have hη'0 : 0 < η' := div_pos hη (by positivity)
  have hch : ∀ i ∈ s, ∃ φ : ℝ → ℂ, AdmissibleHeight φ ∧
      ∀ᶠ j in atTop, heightDev (N j) (W j) (t j) (G i) H φ ≤ K i / Real.log H + η' :=
    fun i hi => hG i hi H hH η' hη'0
  choose! φ hφ hev using hch
  refine ⟨fun x => ∑ i ∈ s, w i * φ i x, admissibleHeight_sum s w φ hφ, ?_⟩
  filter_upwards [(Filter.eventually_all_finset s).mpr hev] with j hj
  refine (heightDev_sum_le s w F G φ (hW j) hF (t j) H).trans ?_
  have e : ∑ i ∈ s, ‖w i‖ * (K i / Real.log H + η') =
      (∑ i ∈ s, ‖w i‖ * K i) / Real.log H + S * η' := by
    rw [Finset.sum_div, hS, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSη : S * (S * η') ≤ η := by
    rw [← mul_assoc, ← sq, hη', mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc S * ∑ i ∈ s, ‖w i‖ * heightDev (N j) (W j) (t j) (G i) H (φ i)
      ≤ S * ∑ i ∈ s, ‖w i‖ * (K i / Real.log H + η') := by
        gcongr with i hi
        exact hj i hi
    _ = S * (∑ i ∈ s, ‖w i‖ * K i) / Real.log H + S * (S * η') := by
        rw [e, mul_add, mul_div_assoc]
    _ ≤ S * (∑ i ∈ s, ‖w i‖ * K i) / Real.log H + η := by linarith

/-! ### The truncation error of the prime-power reduction -/

theorem sum_shift_le {x : ℕ → ℝ} (hx : ∀ y, 0 ≤ x y) {W : Finset ℕ} {N : ℕ}
    (hW : W ⊆ Finset.Icc 1 N) {h H : ℕ} (hh : h < H) :
    ∑ n ∈ W, x (n + h) ≤ ∑ y ∈ Finset.Icc 1 (N + H), x y := by
  have e : ∑ n ∈ W, x (n + h) = ∑ y ∈ W.map (addRightEmbedding h), x y := by
    rw [Finset.sum_map]; rfl
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hx y
  intro y hy
  obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hy
  have := Finset.mem_Icc.mp (hW hn)
  simp only [addRightEmbedding_apply, Finset.mem_Icc]
  omega

/-- The window sum of the squared short means of a small-in-mean error. -/
theorem sum_norm_sq_shortMean_le {e b : ℕ → ℂ} {B A : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖e x‖ ≤ B) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hA : ∀ X : ℕ, ∑ x ∈ Finset.Icc 1 X, ‖e x‖ ≤ A * X) {W : Finset ℕ} {N H : ℕ}
    (hW : W ⊆ Finset.Icc 1 N) (hH : 1 ≤ H) :
    ∑ n ∈ W, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, b (n + h) * e (n + h)‖ ^ 2 ≤
      B * (A * ((N : ℝ) + H)) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  set a : ℕ → ℝ := fun n => (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ‖e (n + h)‖ with ha
  have hle : ∀ n, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, b (n + h) * e (n + h)‖ ≤ a n := by
    intro n
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    show (H : ℝ)⁻¹ * _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ‖e (n + h)‖
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  have haB : ∀ n, a n ≤ B := by
    intro n
    rw [ha]
    calc (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ‖e (n + h)‖ ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Finset.range H, B := by
          gcongr with h _
          exact hB _
      _ = B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have ha0 : ∀ n, 0 ≤ a n := fun n => (norm_nonneg _).trans (hle n)
  calc ∑ n ∈ W, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, b (n + h) * e (n + h)‖ ^ 2
      ≤ ∑ n ∈ W, B * a n := by
        refine Finset.sum_le_sum fun n _ => ?_
        calc ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, b (n + h) * e (n + h)‖ ^ 2 ≤ a n ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hle n) 2
          _ ≤ B * a n := by rw [sq]; exact mul_le_mul_of_nonneg_right (haB n) (ha0 n)
    _ = B * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∑ n ∈ W, ‖e (n + h)‖) := by
        rw [← Finset.mul_sum, ha]
        simp only [← Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ B * ((H : ℝ)⁻¹ * ∑ _h ∈ Finset.range H, A * ((N : ℝ) + H)) := by
        gcongr with h hh
        refine (sum_shift_le (fun y => norm_nonneg (e y)) hW (Finset.mem_range.mp hh)).trans ?_
        refine (hA (N + H)).trans (le_of_eq ?_)
        push_cast
        ring
    _ = B * (A * ((N : ℝ) + H)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-! ### The reduction -/

theorem rootQ_pow_pow_eq_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : (rootQ m ^ k) ^ m = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_rootQ hm).pow_eq_one, one_pow]

theorem conj_pow_mod {c : ℂ} {m : ℕ} (hc : c ^ m = 1) {M : ℕ} (hM : m ∣ M) (n : ℕ) :
    conj c ^ (n % M) = conj c ^ n := by
  have hcM : conj c ^ M = 1 := by
    obtain ⟨r, rfl⟩ := hM
    rw [pow_mul, ← map_pow, hc, map_one, one_pow]
  conv_rhs => rw [← Nat.div_add_mod n M, pow_add, pow_mul, hcM, one_pow, one_mul]

end

end GelfondSarnak.Morphic
