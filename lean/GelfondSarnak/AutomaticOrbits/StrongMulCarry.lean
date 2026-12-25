import GelfondSarnak.AutomaticOrbits.StrongMulContract
import GelfondSarnak.GRH.PolynomialBase

/-!
# The unimodular case of `b:z1-one-a`, carry decomposition

Paper: proof of `b:z1-one-a` ("Now assume all weights are unimodular. Write the monomial as
`∏_{j<H} g(m+P(n)+j)^{t_j}` … Unless `r = (m+P(n)) mod q^l > q^l − H`, the monomial is
`(∏_{j<H} (g(r+j)/g(r))^{t_j}) g(m+P(n))^t`. The exceptions contribute `O(Xq^{−δl} + Bq^l)` by
Lemma `b:z1-pull` … The coefficient depends only on `n mod Bq^l`.").

Here the digit character `g^t` is the scalar monomial `G = smdPhi k ∘ g` (`α ↦ α^A conj(α)^B`,
for unimodular `α` equal to `α^{A−B}`), and the coefficient is
`c(r) = conj(G(r)) · monomial(T^r g)` for `r + h ≤ q^l` and zero otherwise.

* `smc_identity`: `monomial(T^z g) = c(z mod q^l) G(z)` off the carry exceptions.
* `smc_carry_bound`: for fixed `l`, the sum is at most `Dq^l` times a bound on the progression
  sums of `G(m + P(n))` plus twice the weighted number of carry exceptions.
* `SmRateProg`, `SmAperProg`: the progression estimates for `G(m + P(n))` (intermediate
  statements, proved in `StrongMulRate.lean` and `StrongMulAper.lean`).
* `smc_rate_of_prog`, `smc_aper_of_prog`: the unimodular case from them, with Lemma `b:z1-pull`
  (`Automata.rational_polynomial_shifted_pullback`) for the exceptions; power saving with
  `q^l ≈ X^θ`, resp. `l` fixed first and then `X → ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped ComplexConjugate

/-- The carry coefficient `c(r)` at level `l`. -/
def smcCoef (q : ℕ) (g : ℕ → ℂ) {h : ℕ} (k : Fin h ⊕ Fin h →₀ ℕ) (l r : ℕ) : ℂ :=
  if r + h ≤ q ^ l then
    conj (smdPhi k (g r)) * smObs (MvPolynomial.monomial k 1) (cfOrbShift r g)
  else 0

section Carry

variable {q : ℕ} (hq : 2 ≤ q) {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g)
  (hsm : StronglyQMultiplicative q g) (hunit : ∀ n, ‖g n‖ = 1)
  {h : ℕ} (k : Fin h ⊕ Fin h →₀ ℕ)
include hq hg hsm hunit

theorem smc_coef_norm (l r : ℕ) : ‖smcCoef q g k l r‖ ≤ 1 := by
  unfold smcCoef
  split_ifs
  · rw [norm_mul, Complex.norm_conj, smd_phi_norm k (hunit r), one_mul]
    exact smd_monomial_norm_le k fun j _ => smd_norm_le_one hsm hq hg _
  · rw [norm_zero]; exact zero_le_one

omit hg in
/-- Paper: proof of `b:z1-one-a`, the carry decomposition off the exceptions. -/
theorem smc_identity (l z : ℕ) (hz : z % q ^ l + h ≤ q ^ l) :
    smObs (MvPolynomial.monomial k 1) (cfOrbShift z g) =
      smcCoef q g k l (z % q ^ l) * smdPhi k (g z) := by
  set r := z % q ^ l with hr
  set Z := z / q ^ l with hZ
  have hzZ : q ^ l * Z + r = z := Nat.div_add_mod z (q ^ l)
  have h1 : ∀ j : ℕ, j < h →
      cfOrbShift z g j = (fun i => (fun _ : ℕ => g Z) i * cfOrbShift r g i) j := by
    intro j hj
    simp only [cfOrbShift]
    rw [← hzZ, add_assoc, smd_pow_mul_add hsm hq l Z (r + j) (by omega)]
  rw [smd_monomial_congr k h1, smd_monomial_mul]
  unfold smcCoef
  simp only [hz, ↓reduceIte]
  have hG : smdPhi k (g z) = smdPhi k (g Z) * smdPhi k (g r) := by
    have := smd_pow_mul_add (smd_phi_sqm k hsm) hq l Z r (Nat.mod_lt _ (pow_pos (by omega) l))
    rw [hzZ] at this
    exact this
  rw [hG]
  have hc : conj (smdPhi k (g r)) * smdPhi k (g r) = 1 := by
    rw [Complex.conj_mul', smd_phi_norm k (hunit r)]; simp
  change smdPhi k (g Z) * smObs (MvPolynomial.monomial k 1) (cfOrbShift r g) = _
  calc smdPhi k (g Z) * smObs (MvPolynomial.monomial k 1) (cfOrbShift r g)
      = (conj (smdPhi k (g r)) * smdPhi k (g r)) * smdPhi k (g Z) *
          smObs (MvPolynomial.monomial k 1) (cfOrbShift r g) := by rw [hc, one_mul]
    _ = _ := by ring

/-- The carry exceptions at level `l` and shift `m`. -/
def smcExc (q : ℕ) (h : ℕ) (l : ℕ) (r : ZMod (q ^ l)) : Prop := q ^ l < r.val + h

/-- Paper: proof of `b:z1-one-a` ("Unless `r = (m+P(n)) mod q^l > q^l − H` … The coefficient
depends only on `n mod Bq^l`"): at a fixed level `l`, the monomial sum is at most `Dq^l` times a
bound `B` for the progression sums of `G(m + P(n))` modulo `Dq^l`, plus twice the weighted number
of carry exceptions. -/
theorem smc_carry_bound {P : Polynomial ℚ} (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {D : ℕ} (hD0 : 0 < D) (hD : ∀ L n : ℕ, (L : ℤ) ∣ intEval P (n + D * L) - intEval P n)
    (l m m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (u : ℕ → ℂ) {Cu : ℝ} (hu : ∀ n, ‖u n‖ ≤ Cu) {B : ℝ}
    (hB : ∀ ρ, ρ < D * q ^ l →
      ‖∑ n ∈ (Finset.Icc m₁ m₂).filter (fun n => n % (D * q ^ l) = ρ),
          u n * smdPhi k (g (m + (intEval P n).toNat))‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc m₁ m₂, u n *
        smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤
      ((D * q ^ l : ℕ) : ℝ) * B + 2 * Cu *
        (((Finset.Icc 1 m₂).filter (fun n =>
          smcExc q h l ((intEval P n + (m : ℤ) : ℤ) : ZMod (q ^ l)))).card : ℝ) := by
  have hCu : 0 ≤ Cu := (norm_nonneg _).trans (hu 0)
  have hql : 0 < q ^ l := pow_pos (by omega) l
  set R := D * q ^ l with hR
  have hR0 : 0 < R := Nat.mul_pos hD0 hql
  set res : ℕ → ZMod (q ^ l) := fun n => ((intEval P n + (m : ℤ) : ℤ) : ZMod (q ^ l)) with hres
  set cc : ℕ → ℂ := fun n => smcCoef q g k l (res n).val with hcc
  set M : ℕ → ℂ := fun n =>
    smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat (cfOrbShift m g)) with hM
  set G : ℕ → ℂ := fun n => smdPhi k (g (m + (intEval P n).toNat)) with hGdef
  have hccper : ∀ n, cc n = cc (n % R) := by
    intro n
    simp only [hcc, hres]
    rw [smp_zmod_periodic hD (q ^ l) (m : ℤ) n]
  have hcc1 : ∀ n, ‖cc n‖ ≤ 1 := fun n => smc_coef_norm hq hg hsm hunit k l _
  -- the identity off the exceptions
  have hid : ∀ n, 1 ≤ n → ¬ smcExc q h l (res n) → M n = cc n * G n := by
    intro n hn hexc
    have hnn := smk_intEval_nonneg hPn hn
    have hval : (res n).val = (m + (intEval P n).toNat) % q ^ l := by
      rw [hres, smk_res_val hnn m (q ^ l), Nat.add_comm]
    simp only [smcExc, not_lt] at hexc
    rw [hval] at hexc
    simp only [hM, hcc, hGdef]
    rw [smk_shift_shift, hval]
    exact smc_identity hq hsm hunit k l _ hexc
  have hsplit : ∑ n ∈ Finset.Icc m₁ m₂, u n * M n =
      ∑ n ∈ Finset.Icc m₁ m₂, cc n * (u n * G n) +
        ∑ n ∈ Finset.Icc m₁ m₂, u n * (M n - cc n * G n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  change ‖∑ n ∈ Finset.Icc m₁ m₂, u n * M n‖ ≤ _
  rw [hsplit]
  have hmain : ‖∑ n ∈ Finset.Icc m₁ m₂, cc n * (u n * G n)‖ ≤ (R : ℝ) * B :=
    smp_sum_periodic _ hR0 cc (fun n => u n * G n) hccper hcc1 hB
  have herr : ‖∑ n ∈ Finset.Icc m₁ m₂, u n * (M n - cc n * G n)‖ ≤
      2 * Cu * (((Finset.Icc 1 m₂).filter (fun n => smcExc q h l (res n))).card : ℝ) := by
    have hpt : ∀ n ∈ Finset.Icc m₁ m₂, ‖u n * (M n - cc n * G n)‖ ≤
        if smcExc q h l (res n) then 2 * Cu else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.mp hn).1
      by_cases hexc : smcExc q h l (res n)
      · simp only [hexc, ↓reduceIte]
        rw [norm_mul]
        have hM1 : ‖M n‖ ≤ 1 := smd_monomial_norm_le k fun j _ => smd_norm_le_one hsm hq hg _
        have hG1 : ‖G n‖ = 1 := smd_phi_norm k (hunit _)
        have h2 : ‖M n - cc n * G n‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, hG1, mul_one]
          linarith [hcc1 n]
        calc ‖u n‖ * ‖M n - cc n * G n‖ ≤ Cu * 2 :=
              mul_le_mul (hu n) h2 (norm_nonneg _) hCu
          _ = 2 * Cu := by ring
      · simp only [hexc, ↓reduceIte]
        rw [hid n hn1 hexc, sub_self, mul_zero, norm_zero]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : (Finset.Icc m₁ m₂).filter (fun n => smcExc q h l (res n)) ⊆
        (Finset.Icc 1 m₂).filter (fun n => smcExc q h l (res n)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    exact_mod_cast Finset.card_le_card hsub
  calc _ ≤ ‖∑ n ∈ Finset.Icc m₁ m₂, cc n * (u n * G n)‖ +
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * (M n - cc n * G n)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hmain herr

end Carry

/-- The carry exceptions are at most `h` residues. -/
theorem smc_exc_card {q : ℕ} (h l : ℕ) [NeZero (q ^ l)] :
    (Finset.univ.filter (fun r : ZMod (q ^ l) => smcExc q h l r)).card ≤ h := by
  have hsub : (Finset.univ.filter (fun r : ZMod (q ^ l) => smcExc q h l r)).image ZMod.val ⊆
      Finset.Ico (q ^ l - h) (q ^ l) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hr' : q ^ l < r.val + h := (Finset.mem_filter.mp hr).2
    have hlt : r.val < q ^ l := ZMod.val_lt r
    exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
  rw [← Finset.card_image_of_injective _ (ZMod.val_injective (q ^ l))]
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

/-- The pullback applied to the carry exceptions (`b:z1-pull`, target saving `1/2`). -/
theorem smc_exc_count {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℚ} (hP : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (h : ℕ) :
    ∃ δ C' : ℝ, 0 < δ ∧ 0 < C' ∧ ∀ (l m N : ℕ),
      (((Finset.Icc 1 N).filter (fun n =>
          smcExc q h l ((intEval P n + (m : ℤ) : ℤ) : ZMod (q ^ l)))).card : ℝ) ≤
        C' * (h + 1) * N * ((q : ℝ) ^ l) ^ (-δ) + 2 * (q : ℝ) ^ l := by
  have hint : Automata.IntegerValuedOnPositive P := by
    intro n _
    obtain ⟨z, hz⟩ := hP n
    exact ⟨z, hz.symm⟩
  obtain ⟨D', _hD', δ, C', hδ, hC', hpb⟩ :=
    Automata.rational_polynomial_shifted_pullback P hint hdeg q hq (1 / 2) (by norm_num)
  refine ⟨δ, C', hδ, hC', fun l m N => ?_⟩
  have : NeZero (q ^ l) := ⟨pow_ne_zero l (by omega)⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hcard : (Nat.card {r : ZMod (q ^ l) // smcExc q h l r} : ℝ) ≤
      (h : ℝ) * (q : ℝ) ^ ((1 - 1 / 2) * (l : ℝ)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 : (((Finset.univ.filter (fun r : ZMod (q ^ l) => smcExc q h l r)).card : ℕ) : ℝ) ≤ h := by
      exact_mod_cast smc_exc_card h l
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 - 1 / 2) * (l : ℝ)) :=
      Real.one_le_rpow hq1 (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  obtain ⟨-, -, hcount⟩ := hpb l h (Nat.cast_nonneg _) (m : ℤ) (smcExc q h l) hcard
  exact hcount N

/-! ## The progression estimates for `G(m + P(n))` -/

/-- Intermediate statement (proof of `b:z1-one-a`, quantitative part): for the digit
character `G` the sums of `μ, λ` times `G(m + P(n))` on every progression and interval in
`[1, X]` are `O(X^{1−η})`, uniformly in the genuine shift `m`, the modulus and the residue. -/
def SmRateProg (G : ℕ → ℂ) (P : Polynomial ℚ) : Prop :=
  ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ (m R ρ m₁ m₂ : ℕ), 0 < R → 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
    ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ‖∑ n ∈ (Finset.Icc m₁ m₂).filter (fun n => n % R = ρ),
          (u.value n : ℂ) * G (m + (intEval P n).toNat)‖ ≤ C * X ^ (1 - η)

/-- Intermediate statement (proof of `b:aperiodic-orbit` (b)): for the digit character `G`,
a fixed weight `u`, and every fixed modulus `R`, the sums of `u(n) G(m + P(n))` on progressions
modulo `R` and intervals in `[1, X]` are `o(X)`, uniformly in the genuine shift `m`. -/
def SmAperProg (G : ℕ → ℂ) (P : Polynomial ℚ) (u : ℕ → ℂ) : Prop :=
  ∀ R : ℕ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (m ρ m₁ m₂ : ℕ),
    1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖∑ n ∈ (Finset.Icc m₁ m₂).filter (fun n => n % R = ρ), u n * G (m + (intEval P n).toNat)‖ ≤
        ε * X

/-- Paper: proof of `b:z1-one-a`, unimodular case, power saving: carry decomposition at
`q^l ≈ X^θ`, `θ = min(η₀/2, 1/2)`, with Lemma `b:z1-pull` for the exceptions. -/
theorem smc_rate_of_prog {q : ℕ} (hq : 2 ≤ q) {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g)
    (hsm : StronglyQMultiplicative q g) (hunit : ∀ n, ‖g n‖ = 1)
    {P : Polynomial ℚ} (hP : IntegerValued P) (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (hdeg : 1 ≤ P.natDegree) {h : ℕ} (k : Fin h ⊕ Fin h →₀ ℕ)
    (hprog : SmRateProg (fun n => smdPhi k (g n)) P) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ m : ℕ,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * smObs (MvPolynomial.monomial k 1)
            (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤ C * X ^ (1 - η) := by
  obtain ⟨η₀, C₀, hη₀, hC₀⟩ := hprog
  obtain ⟨D, hD0, hD⟩ := smp_periodic hP
  obtain ⟨δ, C', hδ, hC', hcount⟩ := smc_exc_count hq hP hdeg h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set C₁ := max C₀ 0 with hC₁
  set θ : ℝ := min (η₀ / 2) (1 / 2) with hθdef
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hθη : θ ≤ η₀ / 2 := min_le_left _ _
  have hθh : θ ≤ 1 / 2 := min_le_right _ _
  set η : ℝ := min (η₀ / 2) (min (θ * δ) (1 / 2)) with hηdef
  have hη : 0 < η := by rw [hηdef]; positivity
  have hη1 : η ≤ η₀ / 2 := min_le_left _ _
  have hη2 : η ≤ θ * δ := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, D * C₁ + 2 * C' * (h + 1) * (q : ℝ) ^ δ + 4, hη, ?_⟩
  intro X hX m u hu m₁ m₂ hm₁ hm₂
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨l, hl, hsave⟩ := smp_level hq hX1 hθ.le
  have hB : ∀ ρ, ρ < D * q ^ l →
      ‖∑ n ∈ (Finset.Icc m₁ m₂).filter (fun n => n % (D * q ^ l) = ρ),
          (u.value n : ℂ) * smdPhi k (g (m + (intEval P n).toNat))‖ ≤ C₁ * X ^ (1 - η₀) := by
    intro ρ _
    refine (hC₀ X hX m (D * q ^ l) ρ m₁ m₂ (Nat.mul_pos hD0 (pow_pos (by omega) l)) hm₁ hm₂
      u hu).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _)
  have hcb := smc_carry_bound hq hg hsm hunit k hPn hD0 hD l m m₁ m₂ hm₁
    (fun n => (u.value n : ℂ)) (Cu := 1) (fun n => GRH.signedWeight_norm_le_one u hu n) hB
  have hc := hcount l m m₂
  have hXa : ∀ a : ℝ, X * X ^ (-a) = X ^ (1 - a) := by
    intro a
    rw [show 1 - a = 1 + -a by ring, Real.rpow_add hX0, Real.rpow_one]
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hql0 : (0 : ℝ) < (q : ℝ) ^ l := pow_pos hq0 l
  -- the main term
  have e1 : ((D * q ^ l : ℕ) : ℝ) * (C₁ * X ^ (1 - η₀)) ≤ D * C₁ * X ^ (1 - η) := by
    push_cast
    have h1 : (q : ℝ) ^ l * X ^ (1 - η₀) ≤ X ^ (1 - η) := by
      calc (q : ℝ) ^ l * X ^ (1 - η₀) ≤ X ^ θ * X ^ (1 - η₀) :=
            mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hX0.le _)
        _ = X ^ (1 - (η₀ - θ)) := by rw [← Real.rpow_add hX0]; ring_nf
        _ ≤ X ^ (1 - η) := smp_rpow_mono hX1 (by linarith)
    calc (D : ℝ) * (q : ℝ) ^ l * (C₁ * X ^ (1 - η₀)) = D * C₁ * ((q : ℝ) ^ l * X ^ (1 - η₀)) := by
          ring
      _ ≤ D * C₁ * X ^ (1 - η) := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the exceptions
  have e2 : C' * (h + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ) ≤
      C' * (h + 1) * (q : ℝ) ^ δ * X ^ (1 - η) := by
    calc C' * (h + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ)
        ≤ C' * (h + 1) * X * ((q : ℝ) ^ δ * X ^ (-(θ * δ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm₂ (by positivity)) (hsave δ hδ.le)
            (Real.rpow_nonneg hql0.le _) (by positivity)
      _ = C' * (h + 1) * (q : ℝ) ^ δ * (X * X ^ (-(θ * δ))) := by ring
      _ = C' * (h + 1) * (q : ℝ) ^ δ * X ^ (1 - θ * δ) := by rw [hXa]
      _ ≤ C' * (h + 1) * (q : ℝ) ^ δ * X ^ (1 - η) :=
          mul_le_mul_of_nonneg_left (smp_rpow_mono hX1 hη2) (by positivity)
  have e3 : (q : ℝ) ^ l ≤ X ^ (1 - η) :=
    hl.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  calc _ ≤ _ := hcb
    _ ≤ D * C₁ * X ^ (1 - η) + 2 * 1 *
          (C' * (h + 1) * (q : ℝ) ^ δ * X ^ (1 - η) + 2 * X ^ (1 - η)) := by
        apply add_le_add e1
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
    _ = (D * C₁ + 2 * C' * (h + 1) * (q : ℝ) ^ δ + 4) * X ^ (1 - η) := by ring

/-- `(q^l)^{−δ}` is eventually small. -/
theorem smc_level_small {q : ℕ} (hq : 2 ≤ q) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ l : ℕ, ((q : ℝ) ^ l) ^ (-δ) ≤ c := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (c ^ (-(1 / δ))) hq1
  refine ⟨l, ?_⟩
  have hpos : 0 < c ^ (-(1 / δ)) := Real.rpow_pos_of_pos hc _
  calc ((q : ℝ) ^ l) ^ (-δ) ≤ (c ^ (-(1 / δ))) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos hpos hl.le (by linarith)
    _ = c := by
        rw [← Real.rpow_mul hc.le]
        rw [show -(1 / δ) * -δ = 1 by field_simp, Real.rpow_one]

/-- Paper: proof of `b:aperiodic-orbit` (b), unimodular case ("In the unimodular case fix the
low cutoff `l` first. Its carry exceptions cost `O(‖u‖_∞(Xq^{−δl} + Bq^l))` … First let `X` tend
to infinity, then `l`."). -/
theorem smc_aper_of_prog {q : ℕ} (hq : 2 ≤ q) {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g)
    (hsm : StronglyQMultiplicative q g) (hunit : ∀ n, ‖g n‖ = 1)
    {P : Polynomial ℚ} (hP : IntegerValued P) (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (hdeg : 1 ≤ P.natDegree) {h : ℕ} (k : Fin h ⊕ Fin h →₀ ℕ) {u : ℕ → ℂ}
    (hub : Morphic.BoundedSeq u) (hprog : SmAperProg (fun n => smdPhi k (g n)) P u) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖∑ n ∈ Finset.Icc m₁ m₂, u n * smObs (MvPolynomial.monomial k 1)
          (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤ ε * X := by
  intro ε hε
  obtain ⟨Cu₀, hCu₀⟩ := hub
  set Cu := max Cu₀ 1 with hCudef
  have hCu : 1 ≤ Cu := le_max_right _ _
  have hu : ∀ n, ‖u n‖ ≤ Cu := fun n => (hCu₀ n).trans (le_max_left _ _)
  obtain ⟨D, hD0, hD⟩ := smp_periodic hP
  obtain ⟨δ, C', hδ, hC', hcount⟩ := smc_exc_count hq hP hdeg h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨l, hl⟩ := smc_level_small hq hδ
    (c := ε / (3 * (2 * Cu * (C' * (h + 1))))) (by positivity)
  set R := D * q ^ l with hR
  have hR0 : 0 < R := Nat.mul_pos hD0 (pow_pos (by omega) l)
  obtain ⟨X₁, hX₁⟩ := hprog R hR0 (ε / (3 * R)) (by positivity)
  refine ⟨max X₁ (max 1 (12 * Cu * (q : ℝ) ^ l / ε)), fun X hX m m₁ m₂ hm₁ hm₂ => ?_⟩
  have hXX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXq : 12 * Cu * (q : ℝ) ^ l / ε ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX0 : 0 < X := by linarith
  have hB : ∀ ρ, ρ < D * q ^ l →
      ‖∑ n ∈ (Finset.Icc m₁ m₂).filter (fun n => n % (D * q ^ l) = ρ),
          u n * smdPhi k (g (m + (intEval P n).toNat))‖ ≤ ε / (3 * R) * X :=
    fun ρ _ => hX₁ X hXX₁ m ρ m₁ m₂ hm₁ hm₂
  have hcb := smc_carry_bound hq hg hsm hunit k hPn hD0 hD l m m₁ m₂ hm₁ u hu hB
  have hc := hcount l m m₂
  have hR' : ((D * q ^ l : ℕ) : ℝ) * (ε / (3 * R) * X) = ε / 3 * X := by
    rw [← hR]
    have : (R : ℝ) ≠ 0 := by exact_mod_cast hR0.ne'
    field_simp
  have hK : 0 < 2 * Cu * (C' * (h + 1)) := by positivity
  have e1 : 2 * Cu * (C' * (h + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ)) ≤ ε / 3 * X := by
    have hm₂0 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
    calc 2 * Cu * (C' * (h + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ))
        = (2 * Cu * (C' * (h + 1))) * ((q : ℝ) ^ l) ^ (-δ) * m₂ := by ring
      _ ≤ (2 * Cu * (C' * (h + 1))) * (ε / (3 * (2 * Cu * (C' * (h + 1))))) * X := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hl hK.le) hm₂ hm₂0
          exact mul_nonneg hK.le (by positivity)
      _ = ε / 3 * X := by field_simp
  have e2 : 2 * Cu * (2 * (q : ℝ) ^ l) ≤ ε / 3 * X := by
    rw [div_le_iff₀ hε] at hXq
    nlinarith
  calc _ ≤ _ := hcb
    _ ≤ ε / 3 * X + 2 * Cu * (C' * (h + 1) * (m₂ : ℝ) * ((q : ℝ) ^ l) ^ (-δ) +
          2 * (q : ℝ) ^ l) := by
        rw [hR']
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ ε * X := by nlinarith

end GelfondSarnak.AutomaticOrbits
