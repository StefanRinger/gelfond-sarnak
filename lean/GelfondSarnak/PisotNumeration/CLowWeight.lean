import GelfondSarnak.PisotNumeration.CLowCancel
import GelfondSarnak.Pisot.Fejer

/-!
# Fejér-power direction laws

Paper, c:pisot-lower-elimination (proof): "For a discarded ordinary window weight `p ∈ [M]` by
a smooth density … supported in a box … Its absolute Fourier sum is `O(Q^2)` … The individual
tests show that both evaluated weights have mean `1 + O(Q^{-20})`; the mixed tests give
target-character means `O(Q^{-20})`."

We use finite trigonometric weights instead of smooth densities. For basic integral rows
`k_ι ∈ ℤ^n` (`ι ∈ I`), a vector `α ∈ ℝ^n`, a degree `D` and a power `r`, put `x_ι = k_ι · α` and
`G(t) = ∏_{ι, i < r} D^{-1} ∑_{d < D} e(t d x_ι) = #A^{-1} ∑_{a ∈ A} e(t κ(a) · α)`,
`A = (I × [r] → [D])`, `κ(a) = ∑_{(ι,i)} a_{ι,i} k_ι`. The weight of `p ∈ [M]` is `|G(p)|²`.

* `clow_weight_sum`: `∑_p |G(p)|² e(p y) = #A^{-2} ∑_{a,b} ∑_p e(p((κ(a) − κ(b))·α + y))`;
* `clow_weight_norm_lower`: if `‖κ(a)‖ ≤ B` and the nonzero differences are `gap`-far from `ℤ`,
  then `∑_p |G(p)|² ≥ M/(2B+1)^n − 1/(2 gap)` (collision probability ≥ `1/#values`);
* `clow_weight_char`: if all `(κ(a) − κ(b))·α + y` are `gap`-far from `ℤ`, then
  `|∑_p |G(p)|² e(p y)| ≤ 1/(2 gap)`;
* `clow_weight_far`: `|G(t)|² ≤ (2D‖t x_ι‖)^{-2r}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Finset
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The frequency `κ(a) = ∑_{(ι,i)} a_{ι,i} k_ι`. -/
def clowFreq {D r : ℕ} (k : I → Fin n → ℤ) (a : I × Fin r → Fin D) : Fin n → ℤ :=
  ∑ q, ((a q : ℕ) : ℤ) • k q.1

/-- The trigonometric polynomial `G(t) = #A^{-1} ∑_a e(t κ(a)·α)`. -/
def clowG (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (t : ℤ) : ℂ :=
  ((Fintype.card (I × Fin r → Fin D) : ℂ))⁻¹ *
    ∑ a : I × Fin r → Fin D, ePhase ((t : ℝ) * dotR (clowFreq k a) α)

theorem clow_dotR_sub (k l : Fin n → ℤ) (y : Fin n → ℝ) :
    dotR (k - l) y = dotR k y - dotR l y := by
  simp only [dotR, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem clow_dotR_freq {D r : ℕ} (k : I → Fin n → ℤ) (a : I × Fin r → Fin D) (y : Fin n → ℝ) :
    dotR (clowFreq k a) y = ∑ q, ((a q : ℕ) : ℝ) * dotR (k q.1) y := by
  unfold clowFreq dotR
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- `|G(t)|² e(ty)` expanded over pairs. -/
theorem clow_normSq_G_mul (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (t : ℤ) (y : ℝ) :
    ((‖clowG D r k α t‖ ^ 2 : ℝ) : ℂ) * ePhase ((t : ℝ) * y) =
      ((Fintype.card (I × Fin r → Fin D) : ℂ) ^ 2)⁻¹ *
        ∑ a : I × Fin r → Fin D, ∑ b : I × Fin r → Fin D,
          ePhase ((t : ℝ) * (dotR (clowFreq k a - clowFreq k b) α + y)) := by
  have hsq : ((‖clowG D r k α t‖ ^ 2 : ℝ) : ℂ) = clowG D r k α t * conj (clowG D r k α t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]
  unfold clowG
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  simp_rw [ePhase_conj]
  have e1 : ∀ a b : I × Fin r → Fin D,
      ePhase ((t : ℝ) * (dotR (clowFreq k a - clowFreq k b) α + y)) =
        ePhase ((t : ℝ) * dotR (clowFreq k a) α) * ePhase (-((t : ℝ) * dotR (clowFreq k b) α)) *
          ePhase ((t : ℝ) * y) := by
    intro a b
    rw [← ePhase_add, ← ePhase_add, clow_dotR_sub]
    ring_nf
  simp_rw [e1]
  have e2 : ∀ (F G : (I × Fin r → Fin D) → ℂ) (E : ℂ),
      ∑ x, ∑ x_1, F x * G x_1 * E = (∑ x, F x) * (∑ x, G x) * E := by
    intro F G E
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  rw [e2]
  ring

/-- `∑_{p < M} e((p+1)z)` has norm at most `1/(2‖z‖)`. -/
theorem clow_sum_draw_le {M : ℕ} {z : ℝ} (hz : 0 < dZ z) :
    ‖∑ p : Fin M, ePhase ((drawStep p : ℝ) * z)‖ ≤ 1 / (2 * dZ z) := by
  have hne : ePhase z ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := (ePhase_eq_one_iff z).1 h
    rw [hm, dZ_intCast] at hz; exact lt_irrefl _ hz
  have e : ∑ p : Fin M, ePhase ((drawStep p : ℝ) * z) =
      ePhase z * ∑ p ∈ range M, ePhase ((p : ℝ) * z) := by
    show ∑ p : Fin M, ePhase ((((p : ℕ) : ℤ) + 1 : ℤ) * z) = _
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun p : ℕ => ePhase ((((p : ℤ) + 1 : ℤ) : ℝ) * z))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← ePhase_add]; push_cast; ring_nf
  rw [e, norm_mul, norm_ePhase, one_mul]
  have h1 := norm_sum_ePhase_le hne M
  have h2 := norm_ePhase_sub_one_ge z
  calc _ ≤ 2 / ‖ePhase z - 1‖ := h1
    _ ≤ 2 / (4 * dZ z) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    _ = 1 / (2 * dZ z) := by field_simp; ring

/-- The weighted character sum expanded over pairs. -/
theorem clow_weight_sum (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (M : ℕ) (y : ℝ) :
    ∑ p : Fin M, ((‖clowG D r k α (drawStep p)‖ ^ 2 : ℝ) : ℂ) * ePhase ((drawStep p : ℝ) * y) =
      ((Fintype.card (I × Fin r → Fin D) : ℂ) ^ 2)⁻¹ *
        ∑ a : I × Fin r → Fin D, ∑ b : I × Fin r → Fin D, ∑ p : Fin M,
          ePhase ((drawStep p : ℝ) * (dotR (clowFreq k a - clowFreq k b) α + y)) := by
  simp_rw [clow_normSq_G_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- Paper, c:pisot-lower-elimination (proof), target-character means: if every
`(κ(a) − κ(b))·α + y` is `gap`-far from the integers, the weighted character sum is at most
`1/(2 gap)`. -/
theorem clow_weight_char (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (M : ℕ) (y : ℝ)
    {gap : ℝ} (hgap : 0 < gap)
    (h : ∀ a b : I × Fin r → Fin D, gap ≤ dZ (dotR (clowFreq k a - clowFreq k b) α + y)) :
    ‖∑ p : Fin M, ((‖clowG D r k α (drawStep p)‖ ^ 2 : ℝ) : ℂ) * ePhase ((drawStep p : ℝ) * y)‖
      ≤ 1 / (2 * gap) := by
  rw [clow_weight_sum]
  set A := Fintype.card (I × Fin r → Fin D)
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hpair : ∀ a b : I × Fin r → Fin D,
      ‖∑ p : Fin M, ePhase ((drawStep p : ℝ) * (dotR (clowFreq k a - clowFreq k b) α + y))‖ ≤
        1 / (2 * gap) := by
    intro a b
    have hz := h a b
    refine (clow_sum_draw_le (lt_of_lt_of_le hgap hz)).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc ((A : ℝ) ^ 2)⁻¹ * ∑ a : I × Fin r → Fin D,
        ‖∑ b : I × Fin r → Fin D, ∑ p : Fin M,
          ePhase ((drawStep p : ℝ) * (dotR (clowFreq k a - clowFreq k b) α + y))‖
      ≤ ((A : ℝ) ^ 2)⁻¹ * ∑ _a : I × Fin r → Fin D, ∑ _b : I × Fin r → Fin D, 1 / (2 * gap) := by
        gcongr with a
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hpair a b)
    _ ≤ 1 / (2 * gap) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rcases (Nat.cast_nonneg A : (0:ℝ) ≤ A).lt_or_eq with hA0 | hA0
        · rw [show (Fintype.card (I × Fin r → Fin D) : ℝ) = A from rfl]
          field_simp
          rfl
        · rw [show (Fintype.card (I × Fin r → Fin D) : ℝ) = A from rfl, ← hA0]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero, zero_mul,
            mul_zero]
          positivity

/-! ### The collision lower bound -/

omit [DecidableEq I] in
/-- At least `#α²/#S` pairs collide under a map into `S`. -/
theorem clow_collision {α γ : Type} [Fintype α] [DecidableEq γ] (f : α → γ) (S : Finset γ)
    (hS : ∀ a, f a ∈ S) :
    ((Fintype.card α : ℝ) ^ 2) ≤ S.card *
      ((Finset.univ : Finset (α × α)).filter fun x => f x.1 = f x.2).card := by
  classical
  have hfib : ∀ s ∈ S, ((Finset.univ.filter fun a => f a = s).card : ℝ) ^ 2 =
      ((Finset.univ : Finset (α × α)).filter fun x => f x.1 = s ∧ f x.2 = s).card := by
    intro s _
    rw [sq, ← Nat.cast_mul, ← Finset.card_product]
    norm_cast
    congr 1
    ext x
    simp [Finset.mem_product]
  have hsum : (Fintype.card α : ℝ) = ∑ s ∈ S, ((Finset.univ.filter fun a => f a = s).card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion, ← Finset.card_univ]
    · norm_cast
      congr 1
      ext a
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨f a, hS a, rfl⟩
    · intro s _ s' _ hss'
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      exact hss' (h1.symm.trans h2)
  have hpairs : (((Finset.univ : Finset (α × α)).filter fun x => f x.1 = f x.2).card : ℝ) =
      ∑ s ∈ S, (((Finset.univ : Finset (α × α)).filter fun x => f x.1 = s ∧ f x.2 = s).card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion]
    · norm_cast
      congr 1
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and]
      constructor
      · intro h; exact ⟨f x.1, hS _, rfl, h.symm⟩
      · rintro ⟨s, -, h1, h2⟩; exact h1.trans h2.symm
    · intro s _ s' _ hss'
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      exact hss' (h1.1.symm.trans h2.1)
  rw [hsum, hpairs, ← Finset.sum_congr rfl hfib]
  exact sq_sum_le_card_mul_sum_sq

/-- Paper, c:pisot-lower-elimination (proof), normalization: the total weight is at least
`M/(2B+1)^n − 1/(2 gap)` when all frequencies have size at most `B` and all nonzero frequency
differences are `gap`-far from resonance. -/
theorem clow_weight_norm_lower (D r : ℕ) (hD : 0 < D) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (M : ℕ)
    {gap : ℝ} (hgap : 0 < gap) (B : ℕ) (hB : ∀ a : I × Fin r → Fin D, ∀ i, |clowFreq k a i| ≤ B)
    (h : ∀ a b : I × Fin r → Fin D, clowFreq k a ≠ clowFreq k b →
      gap ≤ dZ (dotR (clowFreq k a - clowFreq k b) α)) :
    (M : ℝ) / (2 * B + 1) ^ n - 1 / (2 * gap) ≤
      ∑ p : Fin M, ‖clowG D r k α (drawStep p)‖ ^ 2 := by
  classical
  set A := Fintype.card (I × Fin r → Fin D) with hAdef
  have hA : 0 < A := Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, hD⟩⟩
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hw := clow_weight_sum D r k α M 0
  simp only [mul_zero, add_zero, ePhase_zero, mul_one] at hw
  have hre : (∑ p : Fin M, ‖clowG D r k α (drawStep p)‖ ^ 2 : ℝ) =
      ((A : ℝ) ^ 2)⁻¹ * ∑ a : I × Fin r → Fin D, ∑ b : I × Fin r → Fin D,
        (∑ p : Fin M, ePhase ((drawStep p : ℝ) * dotR (clowFreq k a - clowFreq k b) α)).re := by
    have := congrArg Complex.re hw
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at this
    rw [this, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul]
    simp only [Complex.re_sum]
    rfl
  -- each pair
  set coll := ((Finset.univ : Finset ((I × Fin r → Fin D) × (I × Fin r → Fin D))).filter
    fun x => clowFreq k x.1 = clowFreq k x.2).card
  have hpair : ∀ a b : I × Fin r → Fin D,
      (if clowFreq k a = clowFreq k b then (M : ℝ) else 0) - 1 / (2 * gap) ≤
        (∑ p : Fin M, ePhase ((drawStep p : ℝ) * dotR (clowFreq k a - clowFreq k b) α)).re := by
    intro a b
    split_ifs with hab
    · rw [hab, sub_self, dotR_zero_left]
      simp only [mul_zero, ePhase_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Complex.natCast_re]
      linarith [show (0 : ℝ) ≤ 1 / (2 * gap) by positivity]
    · have hz := h a b hab
      have hle := clow_sum_draw_le (M := M) (lt_of_lt_of_le hgap hz)
      have h1 := Complex.abs_re_le_norm
        (∑ p : Fin M, ePhase ((drawStep p : ℝ) * dotR (clowFreq k a - clowFreq k b) α))
      have h2 : 1 / (2 * dZ (dotR (clowFreq k a - clowFreq k b) α)) ≤ 1 / (2 * gap) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have := neg_abs_le (∑ p : Fin M,
        ePhase ((drawStep p : ℝ) * dotR (clowFreq k a - clowFreq k b) α)).re
      linarith
  have hsumpair : (coll : ℝ) * M - (A : ℝ) ^ 2 * (1 / (2 * gap)) ≤
      ∑ a : I × Fin r → Fin D, ∑ b : I × Fin r → Fin D,
        (∑ p : Fin M, ePhase ((drawStep p : ℝ) * dotR (clowFreq k a - clowFreq k b) α)).re := by
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpair a b
    refine le_trans (le_of_eq ?_) h1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Fintype.sum_prod_type' (f := fun a b => if clowFreq k a = clowFreq k b then (M : ℝ) else 0),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [coll]
    push_cast
    ring
  -- the collisions
  set S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B
  have hS : ∀ a : I × Fin r → Fin D, clowFreq k a ∈ S := by
    intro a
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    exact abs_le.1 (hB a i)
  have hcoll := clow_collision (clowFreq k) S hS
  have hScard : (S.card : ℝ) = (2 * B + 1) ^ n := by
    simp only [S, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    rw [show ((B : ℤ) + 1 - -(B : ℤ)) = ((2 * B + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast; ring
  rw [hScard] at hcoll
  have hS0 : (0 : ℝ) < (2 * B + 1) ^ n := by positivity
  rw [hre]
  have hcollM : (M : ℝ) / (2 * B + 1) ^ n ≤ ((A : ℝ) ^ 2)⁻¹ * ((coll : ℝ) * M) := by
    rw [div_le_iff₀ hS0, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    nlinarith
  have := mul_le_mul_of_nonneg_left hsumpair (inv_nonneg.2 (sq_nonneg (A : ℝ)))
  have e3 : ((A : ℝ) ^ 2)⁻¹ * ((A : ℝ) ^ 2 * (1 / (2 * gap))) = 1 / (2 * gap) := by
    field_simp
  rw [mul_sub, e3] at this
  linarith

/-! ### The weight far from the box -/

theorem clow_G_prod (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (t : ℤ) :
    clowG D r k α t = ∏ q : I × Fin r,
      ((D : ℂ)⁻¹ * ∑ d : Fin D, ePhase ((t : ℝ) * ((d : ℕ) * dotR (k q.1) α))) := by
  unfold clowG
  have hs : ∑ a : I × Fin r → Fin D, ePhase ((t : ℝ) * dotR (clowFreq k a) α) =
      ∏ q : I × Fin r, ∑ d : Fin D, ePhase ((t : ℝ) * ((d : ℕ) * dotR (k q.1) α)) := by
    rw [Fintype.prod_sum (fun (q : I × Fin r) (d : Fin D) =>
      ePhase ((t : ℝ) * ((d : ℕ) * dotR (k q.1) α)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [clow_dotR_freq, Finset.mul_sum, ePhase_sum]
  rw [hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [inv_pow]

/-- One factor of `G`: `|D^{-1} ∑_{d<D} e(du)| ≤ min(1, 1/(2D‖u‖))`. -/
theorem clow_factor_le (D : ℕ) (hD : 0 < D) (u : ℝ) :
    ‖(D : ℂ)⁻¹ * ∑ d : Fin D, ePhase ((d : ℕ) * u)‖ ≤ 1 ∧
      (0 < dZ u → ‖(D : ℂ)⁻¹ * ∑ d : Fin D, ePhase ((d : ℕ) * u)‖ ≤ 1 / (2 * D * dZ u)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hs : ∑ d : Fin D, ePhase ((d : ℕ) * u) = ∑ j ∈ range (D - 1 + 1), ePhase (j * u) := by
    rw [Nat.sub_add_cancel hD, Fin.sum_univ_eq_sum_range (fun j : ℕ => ePhase (j * u))]
  rw [norm_mul, norm_inv, Complex.norm_natCast, hs]
  constructor
  · rw [inv_mul_le_iff₀ hD0, mul_one]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ePhase, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.sub_add_cancel hD]
  · intro hu
    have h := norm_sum_ePhase_mul_le (D - 1) hu
    calc (D : ℝ)⁻¹ * ‖∑ j ∈ range (D - 1 + 1), ePhase (j * u)‖ ≤ (D : ℝ)⁻¹ * (1 / (2 * dZ u)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 / (2 * D * dZ u) := by field_simp

/-- Paper, c:pisot-lower-elimination (proof): the weight is small away from the box:
`|G(t)|² ≤ (2D‖t x_ι‖)^{-2r}`, and `|G| ≤ 1`. -/
theorem clow_weight_far (D r : ℕ) (hD : 0 < D) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (t : ℤ) :
    ‖clowG D r k α t‖ ≤ 1 ∧ ∀ ι, 0 < dZ ((t : ℝ) * dotR (k ι) α) →
      ‖clowG D r k α t‖ ^ 2 ≤ (1 / (2 * D * dZ ((t : ℝ) * dotR (k ι) α))) ^ (2 * r) := by
  rw [clow_G_prod]
  have hfac : ∀ q : I × Fin r, ‖(D : ℂ)⁻¹ * ∑ d : Fin D, ePhase ((t : ℝ) * ((d : ℕ) * dotR (k q.1) α))‖
      = ‖(D : ℂ)⁻¹ * ∑ d : Fin D, ePhase ((d : ℕ) * ((t : ℝ) * dotR (k q.1) α))‖ := by
    intro q; congr 3; funext d; ring_nf
  rw [norm_prod]
  simp_rw [hfac]
  refine ⟨Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun q _ => (clow_factor_le D hD _).1, ?_⟩
  intro ι hι
  set f : I × Fin r → ℝ := fun q => ‖(D : ℂ)⁻¹ * ∑ d : Fin D,
    ePhase ((d : ℕ) * ((t : ℝ) * dotR (k q.1) α))‖
  have hf0 : ∀ q, 0 ≤ f q := fun q => norm_nonneg _
  have hf1 : ∀ q, f q ≤ 1 := fun q => (clow_factor_le D hD _).1
  have hle : ∏ q, f q ≤ ∏ q ∈ Finset.univ.filter (fun q : I × Fin r => q.1 = ι), f q := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : I × Fin r => q.1 = ι)]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun q _ => hf0 q) ?_
    exact Finset.prod_le_one₀ (fun q _ => hf0 q) fun q _ => hf1 q
  have hle2 : ∏ q ∈ Finset.univ.filter (fun q : I × Fin r => q.1 = ι), f q ≤
      (1 / (2 * D * dZ ((t : ℝ) * dotR (k ι) α))) ^ r := by
    have hcard : (Finset.univ.filter (fun q : I × Fin r => q.1 = ι)).card = r := by
      rw [show (Finset.univ.filter (fun q : I × Fin r => q.1 = ι)) = ({ι} : Finset I) ×ˢ Finset.univ by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, and_true]]
      simp
    refine le_trans (Finset.prod_le_prod₀ (g := fun _ => 1 / (2 * D * dZ ((t : ℝ) * dotR (k ι) α)))
      (fun q _ => hf0 q) fun q hq => ?_) (le_of_eq (by rw [Finset.prod_const, hcard]))
    have hq1 : q.1 = ι := (Finset.mem_filter.1 hq).2
    have := (clow_factor_le D hD ((t : ℝ) * dotR (k q.1) α)).2 (by rw [hq1]; exact hι)
    simpa [f, hq1] using this
  rw [pow_mul]
  have h3 := hle.trans hle2
  calc (∏ q, f q) ^ 2 ≤ ((1 / (2 * D * dZ ((t : ℝ) * dotR (k ι) α))) ^ r) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun q _ => hf0 q) h3 2
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm r 2]

end GelfondSarnak.PisotNumeration
