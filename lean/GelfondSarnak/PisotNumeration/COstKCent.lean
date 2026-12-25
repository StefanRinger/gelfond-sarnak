import GelfondSarnak.PisotNumeration.COstKCore
import GelfondSarnak.PisotNumeration.COstCStatement
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Marked Ostrowski cube: centers, Bézout and the height

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "By c:ostrowski-density the
indices with `a_{k+1} = a_*` have positive lower density, so a residue class modulo the spacing
contains `≫ h` of them. Writing `d_α = ∑ b_x x` over `ℋ`, `‖d_α θ‖ ≤ ∑ |b_x| ‖x θ‖`, so some
`a_* ∈ ℋ` has `‖a_* θ‖ ≫ ‖d_α θ‖`. Finally `h ≥ log Q / log(A+1)`."

* `costk_density_unif`: uniform positive lower density over a finite set of values;
* `costk_centres`: separated centers with `a_{k+1} = a_*`, `#T ≥ c h - C`;
* `costk_distZ_gcd`: the Bézout bound for `distZ`;
* `costk_first_spec`: properties of `h = costcFirst a Q`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- Uniform positive lower density over a finite set of values. -/
lemma costk_density_unif (S : Finset ℕ) (hS : ∀ x ∈ S, PosLowerDensity {i | a i = x}) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ x ∈ S, ∀ N : ℕ, N₀ ≤ N →
      c * N ≤ ((range N).filter (· ∈ {i | a i = x})).card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, fun x hx => absurd hx (notMem_empty x)⟩
  | insert x S hx ih =>
    obtain ⟨c, hc, N₀, hN⟩ := ih fun y hy => hS y (mem_insert_of_mem hy)
    obtain ⟨c', hc', N₀', hN'⟩ := hS x (mem_insert_self x S)
    refine ⟨min c c', lt_min hc hc', max N₀ N₀', fun y hy N hNN => ?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
        (by convert hN' N (le_of_max_le_right hNN) using 3; exact Finset.ext fun x => by simp only [Finset.mem_filter])
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
        (hN y hy N (le_of_max_le_left hNN))

open Classical in
/-- Paper: c:ostrowski-cube. Separated centers with `a_{k+1} = s`. -/
lemma costk_centres {s : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {N₀ : ℕ}
    (hden : ∀ N : ℕ, N₀ ≤ N → c₀ * N ≤ ((range N).filter (· ∈ {i | a i = s})).card)
    (g K : ℕ) (hg : 1 ≤ g) (h : ℕ) :
    ∃ T : Finset ℕ, (∀ k ∈ T, a (k + 1) = s ∧ K ≤ k ∧ k + K < h) ∧
      (∀ k ∈ T, ∀ k' ∈ T, k < k' → k + g ≤ k') ∧
      c₀ / g * h - ((c₀ * K + c₀ * N₀ + K + 1) / g + 1) ≤ T.card := by
  set N := h - K
  set I := (range N).filter fun i => a i = s ∧ K + 1 ≤ i
  have hI : c₀ * h - (c₀ * K + c₀ * N₀ + K + 1) ≤ I.card := by
    have h1 : ((range N).filter (· ∈ {i | a i = s})).card ≤
        I.card + ((range (K + 1)).filter fun i => a i = s).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro i hi
      simp only [mem_filter, mem_range, Set.mem_ofPred_eq, mem_union, I] at hi ⊢
      by_cases hiK : K + 1 ≤ i
      · exact Or.inl ⟨hi.1, hi.2, hiK⟩
      · exact Or.inr ⟨by omega, hi.2⟩
    have h2 : ((range (K + 1)).filter fun i => a i = s).card ≤ K + 1 :=
      (card_filter_le _ _).trans (by simp)
    have h3 : c₀ * N - c₀ * N₀ ≤ ((range N).filter (· ∈ {i | a i = s})).card := by
      by_cases hN : N₀ ≤ N
      · have := hden N hN; nlinarith
      · push Not at hN
        have : (N : ℝ) ≤ N₀ := by exact_mod_cast hN.le
        have : (0 : ℝ) ≤ ((range N).filter (· ∈ {i | a i = s})).card := Nat.cast_nonneg _
        nlinarith
    have h4 : (h : ℝ) - K ≤ N := by
      have : h ≤ N + K := by omega
      have : (h : ℝ) ≤ N + K := by exact_mod_cast this
      linarith
    have h1' : (((range N).filter (· ∈ {i | a i = s})).card : ℝ) ≤ I.card + (K + 1) := by
      have := h1.trans (Nat.add_le_add_left h2 _); exact_mod_cast this
    nlinarith
  obtain ⟨r, -, hr⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := I) (t := range g) (f := fun i => i % g) (n := I.card / g)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ (by omega))) ⟨0, mem_range.mpr (by omega)⟩
    (by rw [card_range]; exact Nat.mul_div_le _ _)
  set F := I.filter fun i => i % g = r
  refine ⟨F.image (· - 1), fun k hk => ?_, fun k hk k' hk' hl => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    simp only [F, I, mem_filter, mem_range] at hi
    obtain ⟨⟨hiN, his, hiK⟩, _⟩ := hi
    exact ⟨by rw [show i - 1 + 1 = i by omega]; exact his, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    obtain ⟨i', hi', rfl⟩ := mem_image.mp hk'
    simp only [F, I, mem_filter, mem_range] at hi hi'
    have hmod : i % g = i' % g := by rw [hi.2, hi'.2]
    have hlt : i < i' := by omega
    have : g ∣ i' - i := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    obtain ⟨m, hm⟩ := this
    have : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · exact h0
    have : g ≤ i' - i := by rw [hm]; exact Nat.le_mul_of_pos_right g this
    omega
  · have hinj : Set.InjOn (· - 1) (F : Set ℕ) := by
      intro i hi i' hi' he
      have a1 := (mem_filter.mp (mem_filter.mp (mem_coe.mp hi)).1).2.2
      have a2 := (mem_filter.mp (mem_filter.mp (mem_coe.mp hi')).1).2.2
      simp only at he
      omega
    rw [card_image_of_injOn hinj]
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have h5 : ((I.card : ℝ) / g) - 1 ≤ ((I.card / g : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := I.card) (b := g) (by omega)
      have h6 : (I.card : ℝ) < (I.card / g : ℕ) * g + g := by exact_mod_cast this
      rw [div_sub_one hg'.ne', div_le_iff₀ hg']
      linarith
    have h7 : ((I.card / g : ℕ) : ℝ) ≤ F.card := by exact_mod_cast hr
    have h8 : (c₀ * h - (c₀ * K + c₀ * N₀ + K + 1)) / g ≤ (I.card : ℝ) / g :=
      div_le_div_of_nonneg_right hI hg'.le
    have e : c₀ / g * h - ((c₀ * K + c₀ * N₀ + K + 1) / g + 1) =
        (c₀ * h - (c₀ * K + c₀ * N₀ + K + 1)) / g - 1 := by ring
    rw [e]
    linarith

/-! ### Bézout for `distZ` -/

lemma costk_distZ_add (s t : ℝ) : distZ (s + t) ≤ distZ s + distZ t := by
  unfold distZ
  calc |s + t - (round (s + t) : ℝ)| ≤ |s + t - ((round s + round t : ℤ) : ℝ)| :=
        round_le _ _
    _ = |(s - round s) + (t - round t)| := by push_cast; ring_nf
    _ ≤ |s - round s| + |t - round t| := abs_add_le _ _

lemma costk_distZ_zmul (n : ℤ) (t : ℝ) : distZ (n * t) ≤ |(n : ℝ)| * distZ t := by
  unfold distZ
  calc |n * t - (round (n * t) : ℝ)| ≤ |n * t - ((n * round t : ℤ) : ℝ)| := round_le _ _
    _ = |(n : ℝ)| * |t - round t| := by push_cast; rw [← abs_mul]; ring_nf

lemma costk_distZ_nonneg (t : ℝ) : 0 ≤ distZ t := abs_nonneg _

/-- Paper: c:ostrowski-cube. `‖gcd(S) θ‖ ≤ K max_{x ∈ S} ‖x θ‖`. -/
lemma costk_distZ_gcd (S : Finset ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ε : ℝ, 0 ≤ ε →
    (∀ x ∈ S, distZ (x * θ) ≤ ε) → distZ ((S.gcd id : ℕ) * θ) ≤ K * ε := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun θ ε _ _ => ?_⟩
    simp [distZ]
  | insert x S hx ih =>
    obtain ⟨K, hK, hKS⟩ := ih
    set d := S.gcd id
    refine ⟨|(Nat.gcdA x d : ℝ)| + |(Nat.gcdB x d : ℝ)| * K, by positivity, fun θ ε hε hall => ?_⟩
    rw [gcd_insert, id]
    have hg : ((GCDMonoid.gcd x d : ℕ) : ℝ) = x * Nat.gcdA x d + d * Nat.gcdB x d := by
      have := Nat.gcd_eq_gcd_ab x d
      have e : (GCDMonoid.gcd x d : ℕ) = Nat.gcd x d := rfl
      rw [e]; exact_mod_cast this
    rw [hg]
    have h1 := hall x (mem_insert_self x S)
    have h2 := hKS θ ε hε fun y hy => hall y (mem_insert_of_mem hy)
    calc distZ ((x * Nat.gcdA x d + d * Nat.gcdB x d : ℝ) * θ)
        = distZ ((Nat.gcdA x d : ℤ) * (x * θ) + (Nat.gcdB x d : ℤ) * (d * θ)) := by
          congr 1; ring
      _ ≤ distZ ((Nat.gcdA x d : ℤ) * (x * θ)) + distZ ((Nat.gcdB x d : ℤ) * (d * θ)) :=
          costk_distZ_add _ _
      _ ≤ |(Nat.gcdA x d : ℝ)| * distZ (x * θ) + |(Nat.gcdB x d : ℝ)| * distZ (d * θ) :=
          add_le_add (costk_distZ_zmul _ _) (costk_distZ_zmul _ _)
      _ ≤ |(Nat.gcdA x d : ℝ)| * ε + |(Nat.gcdB x d : ℝ)| * (K * ε) := by
          gcongr
      _ = (|(Nat.gcdA x d : ℝ)| + |(Nat.gcdB x d : ℝ)| * K) * ε := by ring

/-! ### The height `h = costcFirst a Q` -/

lemma costk_first_spec (hb : Bounded a A) {Q : ℝ} (hQ : 1 ≤ Q) :
    Q ≤ q a (costcFirst a Q) ∧ (q a (costcFirst a Q - 1) : ℝ) ≤ Q ∧
      Real.log Q ≤ costcFirst a Q * Real.log (A + 1) := by
  have hex : ∃ h, Q ≤ (q a h : ℝ) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt Q (by norm_num : (1 : ℝ) < 2)
    refine ⟨2 * m, hm.le.trans ?_⟩
    have := cost_q_two_pow hb 0 m
    have h0 : q a 0 = 1 := rfl
    rw [h0, mul_one, zero_add] at this
    exact_mod_cast this
  have hdef : costcFirst a Q = Nat.find hex := by unfold costcFirst; rw [dite_eq_left hex]
  have h1 : Q ≤ q a (costcFirst a Q) := by rw [hdef]; exact Nat.find_spec hex
  refine ⟨h1, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (costcFirst a Q) with h0 | h0
    · rw [h0]; simpa using hQ
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [hdef]; push Not at this; exact this.le
  · have h2 := costk_q_pow_le hb 0 (costcFirst a Q)
    have h0 : q a 0 = 1 := rfl
    rw [h0, mul_one, zero_add] at h2
    have h3 : Q ≤ ((A : ℝ) + 1) ^ costcFirst a Q := by
      refine h1.trans ?_; exact_mod_cast h2
    have hQ0 : 0 < Q := by linarith
    calc Real.log Q ≤ Real.log (((A : ℝ) + 1) ^ costcFirst a Q) := Real.log_le_log hQ0 h3
      _ = costcFirst a Q * Real.log (A + 1) := by rw [Real.log_pow]

end GelfondSarnak.PisotNumeration.COst
