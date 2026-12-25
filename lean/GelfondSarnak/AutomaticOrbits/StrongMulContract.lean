import GelfondSarnak.AutomaticOrbits.StrongMulPeriod
import GelfondSarnak.Automata.RationalPolynomialPullback
import GelfondSarnak.PisotNumeration.CFPrmPower

/-!
# The contracting case of `b:z1-one-a`

Paper: proof of `b:z1-one-a` ("Suppose `|g(d)| < 1` for some digit `d`. … Use
Lemma `b:z1-pull` at shift `m + j` and `l = ⌊(log_q X)/4⌋`. The exceptional set has a power
saving. Off it the monomial has modulus at most `|g(d)|^{l/(2q)}`, also a power saving … This case
requires no GRH.").

Deviation in the proof (not in the statement): instead of Markov applied to the exponential of
minus the number of copies of `d`, Markov is applied directly to `|g|`: by strong
multiplicativity the mean of `|g|` over a full residue system modulo `q^l` is
`κ^l`, `κ = q^{−1} ∑_{d<q} |g(d)| < 1` (`smd_sum_norm_le`), so the residues with
`|g(r)| > θ^l`, `θ = (1 + κ)/2`, are at most `q^l θ^l` in number. Off this set the monomial has
modulus at most `θ^l`. The level is `q^l ≤ X^{1/2}`.

* `smk_contract`: the absolute sum of a nonconstant monomial along `T^{P(n)} T^m g` is
  `O(X^{1−η})`, uniformly in the genuine shift `m` and the interval.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.PisotNumeration

/-- The shifted orbit point at a genuine shift. -/
theorem smk_shift_shift (g : ℕ → ℂ) (N m : ℕ) :
    cfOrbShift N (cfOrbShift m g) = cfOrbShift (m + N) g := by
  funext i
  simp only [cfOrbShift, add_assoc]

/-- The residue of `P(n) + a` read in `ZMod L` at an input with `P(n) ≥ 0`. -/
theorem smk_res_val {P : Polynomial ℚ} {n : ℕ} (hn : 0 ≤ intEval P n) (a L : ℕ) :
    ((intEval P n + (a : ℤ) : ℤ) : ZMod L).val = ((intEval P n).toNat + a) % L := by
  have h : intEval P n + (a : ℤ) = (((intEval P n).toNat + a : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hn]
  rw [h, Int.cast_natCast, ZMod.val_natCast]

/-- `P(n) ≥ 0` for `n ≥ 1`. -/
theorem smk_intEval_nonneg {P : Polynomial ℚ} (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ intEval P n :=
  Int.floor_nonneg.mpr (hPn n hn)

/-- `|g(y)| ≤ |g(y mod q^l)|`. -/
theorem smk_low_norm {q : ℕ} (hq : 2 ≤ q) {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g)
    (hsm : StronglyQMultiplicative q g) (l y : ℕ) : ‖g y‖ ≤ ‖g (y % q ^ l)‖ := by
  have hpos : 0 < q ^ l := pow_pos (by omega) l
  have h := smd_pow_mul_add hsm hq l (y / q ^ l) (y % q ^ l) (Nat.mod_lt _ hpos)
  rw [Nat.div_add_mod] at h
  rw [h, norm_mul]
  calc ‖g (y / q ^ l)‖ * ‖g (y % q ^ l)‖ ≤ 1 * ‖g (y % q ^ l)‖ :=
        mul_le_mul_of_nonneg_right (smd_norm_le_one hsm hq hg _) (norm_nonneg _)
    _ = ‖g (y % q ^ l)‖ := one_mul _

/-- Paper: proof of `b:z1-one-a` (Markov for a contracting digit): the residues modulo `q^l`
with `|g(r)| > θ^l` are at most `q^l θ^l` in number when `∑_{d<q} |g(d)| ≤ qθ²`. -/
theorem smk_card_le {q : ℕ} (hq : 2 ≤ q) {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g)
    (hsm : StronglyQMultiplicative q g) {θ : ℝ} (hθ0 : 0 < θ)
    (hκ : ∑ d ∈ Finset.range q, ‖g d‖ ≤ q * θ ^ 2) (l : ℕ) [NeZero (q ^ l)] :
    ((Finset.univ.filter (fun r : ZMod (q ^ l) => θ ^ l < ‖g r.val‖)).card : ℝ) ≤
      (q : ℝ) ^ l * θ ^ l := by
  set T := Finset.univ.filter (fun r : ZMod (q ^ l) => θ ^ l < ‖g r.val‖) with hT
  have h1 : (T.card : ℝ) * θ ^ l ≤ ∑ r ∈ T, ‖g r.val‖ := by
    have := Finset.card_nsmul_le_sum T (fun r : ZMod (q ^ l) => ‖g r.val‖) (θ ^ l)
      (fun r hr => (Finset.mem_filter.mp hr).2.le)
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ r ∈ T, ‖g r.val‖ ≤ ∑ x ∈ Finset.range (q ^ l), ‖g x‖ := by
    rw [← Finset.sum_image (f := fun x => ‖g x‖) (fun a _ b _ hab => ZMod.val_injective _ hab)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (ZMod.val_lt r)
    · intro _ _ _; exact norm_nonneg _
  have h3 := smd_sum_norm_le hsm hq hg l
  have h4 : (∑ d ∈ Finset.range q, ‖g d‖) ^ l ≤ ((q : ℝ) * θ ^ 2) ^ l :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hκ l
  have h5 : ((q : ℝ) * θ ^ 2) ^ l = ((q : ℝ) ^ l * θ ^ l) * θ ^ l := by ring
  have hθl : 0 < θ ^ l := pow_pos hθ0 l
  have := h1.trans (h2.trans (h3.trans (h4.trans h5.le)))
  exact le_of_mul_le_mul_right this hθl

/-- Paper: proof of `b:z1-one-a`, the contracting case (no GRH): for a digit `d₀` with
`|g(d₀)| < 1` and a nonconstant monomial, the absolute sum along `T^{P(n)} T^m g` is
`O(X^{1−η})`, uniformly in the genuine shift `m` and in `[m₁, m₂] ⊂ [1, X]`. -/
theorem smk_contract {q : ℕ} (hq : 2 ≤ q) {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g)
    (hsm : StronglyQMultiplicative q g) {d₀ : ℕ} (hd₀ : d₀ < q) (hcon : ‖g d₀‖ < 1)
    {P : Polynomial ℚ} (hP : IntegerValued P) (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (hdeg : 1 ≤ P.natDegree) {h : ℕ} (k : Fin h ⊕ Fin h →₀ ℕ) (hk : k ≠ 0) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ m m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ∑ n ∈ Finset.Icc m₁ m₂,
        ‖smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤
          C * X ^ (1 - η) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hle1 := smd_norm_le_one hsm hq hg
  -- the contraction parameter
  set s := ∑ d ∈ Finset.range q, ‖g d‖ with hs
  have hs_lt : s < q := by
    have : ∑ d ∈ Finset.range q, ‖g d‖ < ∑ _d ∈ Finset.range q, (1 : ℝ) :=
      Finset.sum_lt_sum (fun d _ => hle1 d) ⟨d₀, Finset.mem_range.mpr hd₀, hcon⟩
    simpa using this
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set κ := s / q with hκdef
  have hκ0 : 0 ≤ κ := div_nonneg hs0 hq0.le
  have hκ1 : κ < 1 := (div_lt_one hq0).mpr hs_lt
  set θ := (1 + κ) / 2 with hθdef
  have hθ0 : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  have hκθ : s ≤ q * θ ^ 2 := by
    have h1 : κ ≤ θ ^ 2 := by rw [hθdef]; nlinarith [sq_nonneg (1 - κ)]
    have h2 : s = q * κ := by rw [hκdef]; field_simp
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 hq0.le
  set ts := -Real.log θ / Real.log q with htsdef
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hts : 0 < ts := div_pos (neg_pos.mpr hlogθ) hlogq
  have hqts : (q : ℝ) ^ (-ts) = θ := by
    rw [Real.rpow_def_of_pos hq0]
    have : Real.log q * -ts = Real.log θ := by
      rw [htsdef]; field_simp
    rw [this, Real.exp_log hθ0]
  have hq1ts : (q : ℝ) ^ (1 - ts) = q * θ := by
    rw [Real.rpow_sub hq0, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hq0.le, hqts]
  have hθl : ∀ l : ℕ, θ ^ l = ((q : ℝ) ^ l) ^ (-ts) := by
    intro l
    rw [← Real.rpow_natCast (q : ℝ) l, ← Real.rpow_mul hq0.le, mul_comm, Real.rpow_mul hq0.le,
      hqts, Real.rpow_natCast]
  -- the pullback
  have hint : Automata.IntegerValuedOnPositive P := by
    intro n _
    obtain ⟨z, hz⟩ := hP n
    exact ⟨z, hz.symm⟩
  obtain ⟨D', _hD', δ, C', hδ, hC', hpb⟩ :=
    Automata.rational_polynomial_shifted_pullback P hint hdeg q hq ts hts
  -- a used position
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, k v₀ ≠ 0 := by
    by_contra hcon'
    push Not at hcon'
    exact hk (Finsupp.ext hcon')
  set j₀ : ℕ := Sum.elim (fun j : Fin h => (j : ℕ)) (fun j : Fin h => (j : ℕ)) v₀ with hj₀
  set η : ℝ := min (min (δ / 2) (ts / 2)) (1 / 2) with hηdef
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηδ : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηts : η ≤ ts / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηh : η ≤ 1 / 2 := min_le_right _ _
  refine ⟨η, 2 * C' * (q : ℝ) ^ δ + 2 + (q : ℝ) ^ ts, hη, ?_⟩
  intro X hX m m₁ m₂ hm₁ hm₂
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨l, hl, hsave⟩ := smp_level hq hX1 (θ := 1 / 2) (by norm_num)
  have : NeZero (q ^ l) := ⟨pow_ne_zero l (by omega)⟩
  set E : ZMod (q ^ l) → Prop := fun r => θ ^ l < ‖g r.val‖ with hE
  have hcardE : (Nat.card {r : ZMod (q ^ l) // E r} : ℝ) ≤ 1 * (q : ℝ) ^ ((1 - ts) * (l : ℝ)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, one_mul, Real.rpow_mul hq0.le, hq1ts,
      Real.rpow_natCast, mul_pow]
    exact smk_card_le hq hg hsm hθ0 hκθ l
  obtain ⟨-, -, hcount⟩ := hpb l 1 zero_le_one ((m + j₀ : ℕ) : ℤ) E hcardE
  -- pointwise bound
  set res : ℕ → ZMod (q ^ l) := fun n => ((intEval P n + ((m + j₀ : ℕ) : ℤ) : ℤ) : ZMod (q ^ l))
    with hres
  have hpt : ∀ n ∈ Finset.Icc m₁ m₂,
      ‖smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤
        (if E (res n) then 1 else 0) + θ ^ l := by
    intro n hn
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.mp hn).1
    have hnn := smk_intEval_nonneg hPn hn1
    set y := cfOrbShift (intEval P n).toNat (cfOrbShift m g) with hy
    have hy1 : ∀ j : ℕ, j < h → ‖y j‖ ≤ 1 := fun j _ => hle1 _
    have hb := smd_monomial_norm_le_coord k hy1 hv₀
    rw [smd_var_norm] at hb
    have hyj : y j₀ = g ((intEval P n).toNat + (m + j₀)) := by
      rw [hy]; simp only [cfOrbShift]; congr 1; ring
    rw [← hj₀, hyj] at hb
    by_cases hEn : E (res n)
    · simp only [hEn, ↓reduceIte]
      exact hb.trans ((hle1 _).trans (le_add_of_nonneg_right (pow_nonneg hθ0.le l)))
    · simp only [hEn, ↓reduceIte, zero_add]
      refine hb.trans ((smk_low_norm hq hg hsm l _).trans ?_)
      have hval : (res n).val = ((intEval P n).toNat + (m + j₀)) % q ^ l := by
        rw [hres]; exact smk_res_val hnn (m + j₀) (q ^ l)
      simp only [hE, not_lt] at hEn
      rwa [hval] at hEn
  have hsum : ∑ n ∈ Finset.Icc m₁ m₂,
      ‖smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤
        (((Finset.Icc 1 m₂).filter (fun n => E (res n))).card : ℝ) + X * θ ^ l := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply add_le_add
    · have hsub : (Finset.Icc m₁ m₂).filter (fun n => E (res n)) ⊆
          (Finset.Icc 1 m₂).filter (fun n => E (res n)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      exact_mod_cast Finset.card_le_card hsub
    · exact mul_le_mul_of_nonneg_right (cfprm_card_Icc_le hm₁ hm₂) (pow_nonneg hθ0.le l)
  have hc : (((Finset.Icc 1 m₂).filter (fun n => E (res n))).card : ℝ) ≤
      C' * (1 + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ) + 2 * (q : ℝ) ^ l := hcount m₂
  have hql0 : (0 : ℝ) < (q : ℝ) ^ l := pow_pos hq0 l
  have hm₂0 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
  have hsδ := hsave δ hδ.le
  have hsts := hsave ts hts.le
  -- assemble
  have hXa : ∀ a : ℝ, X * X ^ (-a) = X ^ (1 - a) := by
    intro a
    rw [show 1 - a = 1 + -a by ring, Real.rpow_add hX0, Real.rpow_one]
  have hcnt : (((Finset.Icc 1 m₂).filter (fun n => E (res n))).card : ℝ) ≤
      2 * C' * (q : ℝ) ^ δ * X ^ (1 - η) + 2 * X ^ (1 - η) := by
    have e1 : C' * (1 + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ) ≤
        2 * C' * (q : ℝ) ^ δ * X ^ (1 - η) := by
      calc C' * (1 + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ)
          ≤ C' * (1 + 1) * X * ((q : ℝ) ^ δ * X ^ (-(1 / 2 * δ))) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hm₂ (by positivity)) hsδ
              (Real.rpow_nonneg hql0.le _) (by positivity)
        _ = 2 * C' * (q : ℝ) ^ δ * (X * X ^ (-(δ / 2))) := by ring_nf
        _ = 2 * C' * (q : ℝ) ^ δ * X ^ (1 - δ / 2) := by rw [hXa]
        _ ≤ 2 * C' * (q : ℝ) ^ δ * X ^ (1 - η) :=
            mul_le_mul_of_nonneg_left (smp_rpow_mono hX1 hηδ) (by positivity)
    have e2 : 2 * (q : ℝ) ^ l ≤ 2 * X ^ (1 - η) := by
      have : X ^ (1 / 2 : ℝ) ≤ X ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      linarith
    linarith
  have hθX : X * θ ^ l ≤ (q : ℝ) ^ ts * X ^ (1 - η) := by
    rw [hθl l]
    calc X * ((q : ℝ) ^ l) ^ (-ts) ≤ X * ((q : ℝ) ^ ts * X ^ (-(1 / 2 * ts))) :=
          mul_le_mul_of_nonneg_left hsts hX0.le
      _ = (q : ℝ) ^ ts * (X * X ^ (-(ts / 2))) := by ring_nf
      _ = (q : ℝ) ^ ts * X ^ (1 - ts / 2) := by rw [hXa]
      _ ≤ (q : ℝ) ^ ts * X ^ (1 - η) :=
          mul_le_mul_of_nonneg_left (smp_rpow_mono hX1 hηts) (by positivity)
  calc _ ≤ _ := hsum
    _ ≤ 2 * C' * (q : ℝ) ^ δ * X ^ (1 - η) + 2 * X ^ (1 - η) + (q : ℝ) ^ ts * X ^ (1 - η) :=
        add_le_add hcnt hθX
    _ = (2 * C' * (q : ℝ) ^ δ + 2 + (q : ℝ) ^ ts) * X ^ (1 - η) := by ring

end GelfondSarnak.AutomaticOrbits
