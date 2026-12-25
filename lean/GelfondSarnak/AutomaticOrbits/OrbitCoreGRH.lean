import GelfondSarnak.Automata.StructuredSignedBounds
import GelfondSarnak.Unconditional.GRHProved

/-!
# Finite sums for the growing-cylinder estimate

Paper, proof of Theorem `thm:automatic-orbit` / Corollary `cor:automatic-rate`
(`integer-automata.tex`, §`b:orbit-points`): "Refining modulo `R` … and cutting into
high-cylinder intervals yields at most `O(V^{2t'})` progression intervals of bounded
coefficients" and "For the separate quantitative conclusion use Lemma `a:grh-progression`."

* `OrbitCoreG.grh_finset_sum`: a finite family of functions `n ↦ 1[n ∈ J_i] g_i(n mod R)` with
  `|g_i| ≤ 1` and `J_i` order connected, summed against `μ` or `λ` on `[m₁, m₂] ⊂ [1, N]`, is at
  most `|I| R C N^{1−γ}` (from `Automata.grh_signed_interval_family_bound`, uniform in `R`, with
  the proved `Unconditional.grhDirichlet`).
* Elementary bounds: products of numbers of modulus at most one
  (`OrbitCoreG.norm_prod_sub_prod_le_sum`), sums split by residues
  (`OrbitCoreG.norm_sum_residue_le`), sums over exceptional sets (`OrbitCoreG.norm_sum_ite_le`,
  `OrbitCoreG.norm_sum_prod_approx_le`), and periodicity on the positive integers
  (`OrbitCoreG.periodic_rep`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.Targets

namespace OrbitCoreG

theorem polynomialExponent_zero_pos : 0 < GRH.polynomialExponent 0 := by
  simp only [GRH.polynomialExponent, GRH.progressionExponent]
  norm_num

/-- Paper: Lemma `a:grh-progression` (with `Unconditional.grhDirichlet`) for a finite family of
progression-interval functions. -/
theorem grh_finset_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (I : Finset ι) (N : ℕ), 2 ≤ N → ∀ R : ℕ, 1 ≤ R →
      ∀ (p : ι → ℕ → Prop) [∀ i, DecidablePred (p i)] (g : ι → ZMod R → ℂ),
      (∀ i ∈ I, ∀ a, ‖g i a‖ ≤ 1) →
      (∀ i ∈ I, ∀ x y z : ℕ, x ≤ y → y ≤ z → p i x → p i z → p i y) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₂ ≤ N →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * ∑ i ∈ I, (if p i n then g i n else 0)‖ ≤
          ((I.card : ℝ) * R) * (C * (N : ℝ) ^ (1 - GRH.polynomialExponent 0)) := by
  obtain ⟨C, hC, hfam⟩ := grh_signed_interval_family_bound Unconditional.grhDirichlet 0
  refine ⟨C, hC, ?_⟩
  intro ι I N hN R hR p _ g hg hp u hu m₁ m₂ hm₁ hm₂
  have : NeZero R := ⟨by omega⟩
  have hord : ∀ x : ↥I × ZMod R,
      Set.OrdConnected (((Finset.Icc m₁ m₂).filter (p x.1) : Finset ℕ) : Set ℕ) := by
    intro x
    rw [Set.ordConnected_iff]
    intro a ha b hb _ y hy
    simp only [Finset.coe_filter, Finset.mem_Icc] at ha hb ⊢
    exact ⟨⟨ha.1.1.trans hy.1, hy.2.trans hb.1.2⟩,
      hp x.1 x.1.2 a y b hy.1 hy.2 ha.2 hb.2⟩
  have h := hfam (↥I × ZMod R) N hN 0 (by simp) R hR (fun x => x.2) (fun x => g x.1 x.2)
    (fun x => (Finset.Icc m₁ m₂).filter (p x.1)) (fun x => hg x.1 x.1.2 x.2) hord
    (fun x n hn => hm₁.trans (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1)
    (fun x n hn => (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2.trans hm₂) u hu
  have hcard : (Fintype.card (↥I × ZMod R) : ℝ) = (I.card : ℝ) * R := by
    rw [Fintype.card_prod, Fintype.card_coe, ZMod.card]
    push_cast
    ring
  rw [hcard] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  have hper : ∀ i : ↥I, ∑ a : ZMod R, g i.1 a *
      ∑ n ∈ ((Finset.Icc m₁ m₂).filter (p i.1)).filter (fun n : ℕ => (n : ZMod R) = a),
        (u.value n : ℂ) * e (Polynomial.eval (n : ℝ) 0) =
      ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i.1), (u.value n : ℂ) * g i.1 n := by
    intro i
    rw [← Finset.sum_fiberwise ((Finset.Icc m₁ m₂).filter (p i.1)) (fun n => (n : ZMod R))
      (fun n => (u.value n : ℂ) * g i.1 n)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [(Finset.mem_filter.1 hn).2, Polynomial.eval_zero, e_zero]
    ring
  calc ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * ∑ i ∈ I, (if p i n then g i n else 0)
      = ∑ i ∈ I, ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i), (u.value n : ℂ) * g i n := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
    _ = ∑ i : ↥I, ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i.1), (u.value n : ℂ) * g i.1 n :=
        (Finset.sum_coe_sort I (fun i => ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i),
          (u.value n : ℂ) * g i n)).symm
    _ = _ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => (hper i).symm

/-- `|∏ a_i − ∏ b_i| ≤ ∑ |a_i − b_i|` for numbers of modulus at most one (the case `A = 1` of
`LocalLaws.norm_prod_sub_prod_le_pow`, copied here). -/
theorem norm_prod_sub_prod_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (a b : α → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih' := ih ha' hb'
    have haj := ha j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hprodb : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hb'
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [hsplit]
    calc ‖a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j‖ * ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr
      _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

/-- Periodicity on the positive integers moves every positive `n` to `n mod R + R` (the
`ℂ`-valued `PrimeLevel.periodic_rep`, copied for arbitrary values). -/
theorem periodic_rep {α : Type*} {h : ℕ → α} {R : ℕ} (hR : 1 ≤ R)
    (hper : ∀ n, 1 ≤ n → h (n + R) = h n) : ∀ n, 1 ≤ n → h n = h (n % R + R) := by
  have hiter : ∀ j m, 1 ≤ m → h (m + R * j) = h m := by
    intro j
    induction j with
    | zero => intro m _; simp
    | succ j ih =>
        intro m hm
        rw [show m + R * (j + 1) = (m + R * j) + R by ring,
          hper _ (le_trans hm (Nat.le_add_right _ _)), ih m hm]
  intro n hn
  have hdiv := Nat.mod_add_div n R
  rcases Nat.eq_zero_or_pos (n / R) with hk | hk
  · rw [hk, mul_zero, add_zero] at hdiv
    rw [hper (n % R) (by omega), hdiv]
  · obtain ⟨k, hk'⟩ : ∃ k, n / R = k + 1 := ⟨n / R - 1, by omega⟩
    rw [hk'] at hdiv
    conv_lhs => rw [← hdiv]
    rw [show n % R + R * (k + 1) = (n % R + R) + R * k by ring]
    exact hiter k _ (by omega)

/-- Splitting a sum by residue classes modulo `R` with bounded coefficients. -/
theorem norm_sum_residue_le {R : ℕ} [NeZero R] (I : Finset ℕ) (f : ℕ → ℂ) (κ : ZMod R → ℂ)
    (hκ : ∀ a, ‖κ a‖ ≤ 1) (E : ℝ)
    (hE : ∀ a : ZMod R, ‖∑ n ∈ I.filter (fun n : ℕ => (n : ZMod R) = a), f n‖ ≤ E) :
    ‖∑ n ∈ I, κ (n : ZMod R) * f n‖ ≤ R * E := by
  rw [← Finset.sum_fiberwise I (fun n => (n : ZMod R))]
  have hrw : ∀ a : ZMod R, ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod R) = a), κ (n : ZMod R) * f n =
      κ a * ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod R) = a), f n := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [(Finset.mem_filter.1 hn).2]
  simp only [hrw]
  calc ‖∑ a : ZMod R, κ a * ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod R) = a), f n‖
      ≤ ∑ a : ZMod R, ‖κ a * ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod R) = a), f n‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod R, E := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul]
        have h0 : 0 ≤ ‖∑ n ∈ I.filter (fun n : ℕ => (n : ZMod R) = a), f n‖ := norm_nonneg _
        nlinarith [hκ a, hE a, norm_nonneg (κ a)]
    _ = R * E := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- A sum of terms of modulus at most one supported on an exceptional set. -/
theorem norm_sum_ite_le (I : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ I, (if p n then f n else 0)‖ ≤ ((I.filter p).card : ℝ) := by
  rw [← Finset.sum_filter]
  calc ‖∑ n ∈ I.filter p, f n‖ ≤ ∑ n ∈ I.filter p, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ I.filter p, (1 : ℝ) := Finset.sum_le_sum fun n _ => hf n
    _ = _ := by simp

/-- Replacing every factor of a product of numbers of modulus at most one costs at most twice
the number of inputs where some factor changes. -/
theorem norm_sum_prod_approx_le {β : Type*} {t' : ℕ} (I : Finset ℕ) (Vs : Finset β)
    (w : ℕ → ℂ) (φ : ℕ → β → ℂ) (a b : Fin t' → β → ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (hφ : ∀ n v, ‖φ n v‖ ≤ 1) (ha : ∀ c v n, ‖a c v n‖ ≤ 1) (hb : ∀ c v n, ‖b c v n‖ ≤ 1) :
    ‖∑ n ∈ I, w n * ∑ v ∈ Vs, φ n v * ((∏ c, a c v n) - ∏ c, b c v n)‖ ≤
      ∑ v ∈ Vs, ∑ c, 2 * ((I.filter fun n => a c v n ≠ b c v n).card : ℝ) := by
  have hpt : ∀ n v c, ‖a c v n - b c v n‖ ≤ 2 * (if a c v n ≠ b c v n then (1 : ℝ) else 0) := by
    intro n v c
    split_ifs with h
    · calc ‖a c v n - b c v n‖ ≤ ‖a c v n‖ + ‖b c v n‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (ha c v n) (hb c v n)
        _ = 2 * 1 := by ring
    · push Not at h
      rw [h, sub_self, norm_zero]
      norm_num
  calc ‖∑ n ∈ I, w n * ∑ v ∈ Vs, φ n v * ((∏ c, a c v n) - ∏ c, b c v n)‖
      ≤ ∑ n ∈ I, ∑ v ∈ Vs, ∑ c, 2 * (if a c v n ≠ b c v n then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hφ n v)).trans ?_
        refine (norm_prod_sub_prod_le_sum Finset.univ _ _ (fun c _ => ha c v n)
          (fun c _ => hb c v n)).trans ?_
        exact Finset.sum_le_sum fun c _ => hpt n v c
    _ = ∑ v ∈ Vs, ∑ c, 2 * ((I.filter fun n => a c v n ≠ b c v n).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]

end OrbitCoreG

end GelfondSarnak.AutomaticOrbits
